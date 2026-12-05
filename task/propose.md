A trajectory is the full step-by-step record of one agent run on a task. The term comes from reinforcement learning, where a trajectory is the sequence of states, actions and rewards in one episode. In the LLM-agent literature it means the logged interaction trace: what the agent saw, what it decided, which tools it called with which arguments, what came back, and its final answer. Benchmarks like SWE-bench and τ-bench literally ship "trajectory" files.
For example, a customer-service agent's trajectory might be:
user_msg("refund my order 4711")
call lookup_order(4711) → {total: 120.00, date: ...}
call issue_refund(4711, 120.00) → ok
reply("Done, refunded €120")
each step with a timestamp.
In your terms, a trajectory is exactly a finite dynamic database. Each step is a timestamped state holding relations like ToolCall(name, args) and Result(name, value), which is what your MFOTL formulas are evaluated over.
"Verification of agent trajectories" in the call means automatically checking whether such a run is acceptable instead of having a human review it. Today that is mostly done with LLM-as-judge or human spot checks. It covers two things:
Process/safety: did the agent follow the rules along the way? This is your monitor's natural job, and it can work online, blocking a bad step before it executes.
Outcome: did it achieve the task? That's less your focus, but a spec can capture parts of it.
There is also a third use you could pitch. Checked trajectories give verifiable rewards for training agents with reinforcement learning, so your monitor could also serve as a reward signal. AgentLTL already does this with plain FO-LTL.