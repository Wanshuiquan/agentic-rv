use std::fmt::Write as _;
use std::io::Write as _;
use std::process::{Command, Stdio};

use crv_core::interval::{Interval, RightBound};
use crv_core::num::ExactRat;
use crv_peregrine::{SinceQueue, SingleAnchor};

#[test]
fn z3_since_verdicts_at_every_prefix() {
    // Times and bounds use thirds. Each pair of booleans is (theta, eta).
    let trace = [
        (0, false, true),
        (0, true, false),
        (1, true, false),
        (2, true, true),
        (2, false, true),
        (3, true, false),
        (4, true, false),
        (5, true, false),
        (5, false, false),
        (8, true, true),
        (10, true, false),
        (13, true, false),
    ];
    let bounds = [
        (0, Some(0), false, false),
        (0, Some(2), false, true),
        (1, Some(3), false, false),
        (1, Some(3), true, true),
        (1, None, true, false),
    ];
    let mut script = String::from("(set-logic QF_LRA)\n(set-option :timeout 5000)\n");
    for (i, (time, theta, eta)) in trace.iter().enumerate() {
        writeln!(script, "(define-fun t{i} () Real (/ {time} 3))").unwrap();
        writeln!(script, "(define-fun theta{i} () Bool {theta})").unwrap();
        writeln!(script, "(define-fun eta{i} () Bool {eta})").unwrap();
    }

    let mut actual = Vec::new();
    for (lower, upper, left_open, right_open) in bounds {
        let interval = Interval {
            left: ExactRat::new(lower, 3),
            right: upper.map_or(RightBound::Infinite, |v| {
                RightBound::Finite(ExactRat::new(v, 3))
            }),
            left_open,
            right_open,
        };
        let mut queue = SinceQueue::new(interval.clone());
        let mut anchor = SingleAnchor::new(interval);
        let lower_op = if left_open { "<" } else { "<=" };
        let upper_op = if right_open { "<" } else { "<=" };
        for (i, (time, theta, eta)) in trace.iter().copied().enumerate() {
            script.push_str("(push 1)\n(assert (or");
            for j in 0..=i {
                write!(
                    script,
                    " (and eta{j} ({lower_op} (/ {lower} 3) (- t{i} t{j}))"
                )
                .unwrap();
                if let Some(upper) = upper {
                    write!(script, " ({upper_op} (- t{i} t{j}) (/ {upper} 3))").unwrap();
                }
                for k in j + 1..=i {
                    write!(script, " theta{k}").unwrap();
                }
                script.push(')');
            }
            script.push_str("))\n(check-sat)\n(pop 1)\n");
            let t = ExactRat::new(time, 3);
            let single = anchor
                .as_mut()
                .map(|anchor| anchor.step(t.clone(), theta, eta));
            let fifo = queue.step_in_place(t, theta, eta);
            actual.push(((lower, upper, left_open, right_open), i, fifo, single));
        }
    }
    script.push_str("(exit)\n");

    let mut child = Command::new("z3")
        .arg("-in")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("z3 must be on PATH");
    let mut stdin = child.stdin.take().unwrap();
    let script = script.as_bytes();
    let output = std::thread::scope(|scope| {
        let writer = scope.spawn(move || stdin.write_all(script));
        let output = child.wait_with_output().expect("wait for z3");
        writer
            .join()
            .expect("z3 writer thread")
            .expect("write z3 input");
        output
    });
    assert!(
        output.status.success(),
        "z3 failed: {}\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    let stdout = std::str::from_utf8(&output.stdout).unwrap();
    let verdicts: Vec<_> = stdout.lines().collect();
    assert_eq!(verdicts.len(), actual.len(), "{stdout}");
    assert!(verdicts.contains(&"sat") && verdicts.contains(&"unsat"));
    for ((interval, i, fifo, single), verdict) in actual.into_iter().zip(verdicts) {
        let expected = match verdict {
            "sat" => true,
            "unsat" => false,
            other => panic!("unexpected Z3 response: {other}"),
        };
        assert_eq!(fifo, expected, "SinceQueue {interval:?}, event {i}");
        if let Some(single) = single {
            assert_eq!(single, expected, "SingleAnchor {interval:?}, event {i}");
        }
    }
}
