module

public import CrvBlock7.Relational

@[expose] public section

namespace CRV.Relational

open RV
open scoped Classical
noncomputable section

variable {σ : Vocabulary} {D A : Type} {n : Nat}

abbrev Hits (σ : Vocabulary) (D : Type) (n : Nat) (A : Type) := RA σ D n (A × Fin n)

def universeOf (c : RA σ D n A) : Hits σ D n A := .product c (.scan .ticks)

def matchFact (c : RA σ D n A) (r : σ.Rel) (args : A → Fin (σ.arity r) → D) :
    Hits σ D n A :=
  .project (fun a => (a.1, a.2.1))
    (.restrict (fun _ a => args a.1 = a.2.2) (.product c (.scan (.relation r))))

def bindData (c : RA σ D n A) : RA σ D n (A × D) := .product c (.scan .adom)

def forget (q : Hits σ D n (A × D)) : Hits σ D n A :=
  .project (fun a => (a.1.1, a.2)) q

/-- Move a hit at j to each i with the prescribed metric and index constraints. -/
def shift (edge : Clock n → Fin n → Fin n → Prop) (q : Hits σ D n A) : Hits σ D n A :=
  .project (fun a => (a.1.1, a.2))
    (.restrict (fun b a => edge b a.2 a.1.2) (.product q (.scan .ticks)))

/-- Remove witness pairs (i,j) having a counterexample k before projecting away j.
The same context row must reach the anchor and every guard position. -/
def guarded (c : RA σ D n A) (edge : Clock n → Fin n → Fin n → Prop)
    (between : Fin n → Fin n → Fin n → Prop) (p q : Hits σ D n A) : Hits σ D n A :=
  let anchors : RA σ D n (A × Fin n × Fin n) :=
    .project (fun a => (a.1.1, a.2, a.1.2))
      (.restrict (fun b a => edge b a.2 a.1.2) (.product q (.scan .ticks)))
  let bad : RA σ D n (A × Fin n × Fin n) :=
    .project (fun a => (a.1.1, a.2))
      (.restrict (fun _ a => between a.2.1 a.2.2 a.1.2)
        (.product (.diff (universeOf c) p) (.product (.scan .ticks) (.scan .ticks))))
  .project (fun a => (a.1, a.2.1)) (.diff anchors bad)

variable (db : Tables σ D n) (c : RA σ D n A) (x : A) (i : Fin n)

@[simp] theorem mem_universeOf :
    (x,i) ∈ (universeOf c).eval db ↔ x ∈ c.eval db := by
  simp [universeOf, RA.eval, Source.rows]

@[simp] theorem mem_matchFact (r : σ.Rel) (args : A → Fin (σ.arity r) → D) :
    (x,i) ∈ (matchFact c r args).eval db ↔
      x ∈ c.eval db ∧ (i, args x) ∈ db.facts r := by
  simp [matchFact, RA.eval, Source.rows, Prod.exists, and_assoc, and_left_comm, and_comm]

@[simp] theorem mem_bindData (d : D) :
    (x,d) ∈ (bindData c).eval db ↔ x ∈ c.eval db ∧ d ∈ db.domain := by
  simp [bindData, RA.eval, Source.rows]

@[simp] theorem mem_forget (q : Hits σ D n (A × D)) :
    (x,i) ∈ (forget q).eval db ↔ ∃ d, ((x,d),i) ∈ q.eval db := by
  simp [forget, RA.eval, Prod.exists, and_assoc, and_comm]

@[simp] theorem mem_shift (edge : Clock n → Fin n → Fin n → Prop) (q : Hits σ D n A) :
    (x,i) ∈ (shift edge q).eval db ↔
      ∃ j, edge db.clock i j ∧ (x,j) ∈ q.eval db := by
  simp [shift, RA.eval, Source.rows, Prod.exists, and_assoc, and_left_comm, and_comm]

theorem mem_guarded (edge : Clock n → Fin n → Fin n → Prop)
    (between : Fin n → Fin n → Fin n → Prop) (p q : Hits σ D n A) :
    (x,i) ∈ (guarded c edge between p q).eval db ↔
      ∃ j, edge db.clock i j ∧ (x,j) ∈ q.eval db ∧
        ∀ k, between i j k → x ∈ c.eval db → (x,k) ∈ p.eval db := by
  simp [guarded, RA.eval, universeOf, Source.rows, Prod.exists,
    and_assoc, and_left_comm, and_comm, not_and]
  refine exists_congr fun j => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h k hk hx
    exact h x k i j hk rfl rfl rfl hx
  · rintro h _ k _ _ hk rfl rfl rfl hx
    exact h k hk hx

/-- Index adjacency is independent of timestamp equality. -/
theorem prev_iff (P : Fin n → Prop) :
    (∃ j : Fin n, j.val + 1 = i.val ∧ P j) ↔
    ∃ _ : 0 < i.val, P ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ := by
  constructor
  · rintro ⟨j,h,hp⟩
    refine ⟨by omega, ?_⟩
    have he : j = (⟨i.val - 1, by omega⟩ : Fin n) := Fin.ext (by simp; omega)
    exact he ▸ hp
  · rintro ⟨h,hp⟩
    exact ⟨⟨i.val - 1, by omega⟩, by simp; omega, hp⟩

theorem next_iff (P : Fin n → Prop) :
    (∃ j : Fin n, i.val + 1 = j.val ∧ P j) ↔
    ∃ h : i.val + 1 < n, P ⟨i.val + 1, h⟩ := by
  constructor
  · rintro ⟨j,h,hp⟩
    refine ⟨by omega, ?_⟩
    have he : j = (⟨i.val + 1, by omega⟩ : Fin n) := Fin.ext h.symm
    exact he ▸ hp
  · rintro ⟨h,hp⟩
    exact ⟨_, rfl, hp⟩

end
end CRV.Relational
