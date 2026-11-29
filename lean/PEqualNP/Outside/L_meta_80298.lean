import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80298_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [1, 5]⟩, ⟨.or, [2, 11]⟩, ⟨.or, [0, 13]⟩, ⟨.or, [4, 10]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [6, 16]⟩, ⟨.or, [12, 17]⟩, ⟨.or, [4, 14]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [19, 20]⟩, ⟨.and, [18, 21]⟩, ⟨.or, [5, 19]⟩, ⟨.and, [8, 23]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [12, 20]⟩, ⟨.and, [25, 26]⟩, ⟨.or, [24, 27]⟩, ⟨.or, [22, 28]⟩], 29⟩

def acceptedOp (g : Gate) : Bool :=
  match g.op with
  | .and | .or => true
  | _ => false

theorem acceptedOpSound (g : Gate) (ok : acceptedOp g = true) :
    g.op = .and ∨ g.op = .or := by
  cases h : g.op <;> simp [acceptedOp, h] at ok ⊢

theorem witnessFit : Monotone2 witness := by
  have legal : witness.gates.all (fun g => acceptedOp g && decide (g.inputs.length ≤ 2)) = true := by
    decide +kernel
  intro g hg
  have passed := List.all_eq_true.mp legal g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at passed
  exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using acceptedOpSound g passed.1,
    passed.2⟩

end PEqualNP.Outside.L_meta_80298_aux

theorem PEqualNP.Outside.L_meta_80298 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 50015328919 (6 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_80298_aux.witness, PEqualNP.Outside.L_meta_80298_aux.witnessFit, by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt; decide, by decide, by decide +kernel⟩
