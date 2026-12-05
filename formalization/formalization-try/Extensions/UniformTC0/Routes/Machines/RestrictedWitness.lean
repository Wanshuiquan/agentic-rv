module

public import Extensions.UniformTC0.Routes.Machines.WordConditional
public import Extensions.UniformTC0.Routes.Machines.PrefixGuardWitness
public import Extensions.UniformTC0.Routes.Machines.LocalCasesWitness

@[expose] public section
namespace RV.Extensions.UniformTC0.Routes.Machines

namespace BoolLinearWitness

/-- Use a witness whose numeric domain has a proved budget after actually
checking that budget on the serialized input. Failure is drained and rejects.
The subtype proof is semantic only; the runtime test is exactly `C.program`. -/
def under {X : Type} {ix : X → List Bool} (p : X → Prop) [DecidablePred p]
    {answer : {x // p x} → Bool}
    (C : BoolLinearWitness ix (fun x => decide (p x)))
    (W : BoolLinearWitness (fun x : {x // p x} => ix x.val) answer) :
    BoolLinearWitness ix (fun x => if h : p x then answer ⟨x,h⟩ else false) := by
  let select : X → Option {x // p x} := fun x => if h : p x then some ⟨x,h⟩ else none
  let marked : X → List Bool := fun x => decide (p x) :: ix x
  let prep := ((WordLinearWitness.ofBool C).fork (WordIdentity.witness ix)).outputCongr
    marked (id : X → X) (by intro x; rfl)
  let guarded := PrefixGuard.guardedWitness W [true] marked select
    (by
      intro x y h
      by_cases hp : p x
      · simp only [select, dif_pos hp, Option.some.injEq] at h
        subst y
        simp [marked,hp]
      · simp [select,hp] at h)
    (by
      intro x h
      by_cases hp : p x
      · simp [select,hp] at h
      · simp [marked,hp,PrefixGuard.headerMatches])
  have he (x : X) : ((select x).map answer).getD false =
      (if h : p x then answer ⟨x,h⟩ else false) := by
    by_cases hp : p x <;> simp [select,hp]
  let result := prep.thenBool guarded
  exact result.congr (by intro x; exact he x)

end BoolLinearWitness
end RV.Extensions.UniformTC0.Routes.Machines
