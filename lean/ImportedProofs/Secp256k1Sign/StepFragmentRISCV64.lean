import ImportedProofs.Secp256k1Sign.StepReplayRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary checkedOp)

set_option maxRecDepth 35000
set_option maxHeartbeats 10000000


open Discv5.LogDistance.RISCV64 (Site)
variable {l : LinkLayout} {base : Word} {s : CPU} {xs ys : List Operation}

def located : Nat → List Operation → List (Nat × Option Operation)
  | _, [] => []
  | n, i :: tail => (n,some i) :: located (n + i.width) tail

def projectSite (i : Site) := (i.offset,aesInstruction (i.encoding.width,i.instr))

def Straight : List Operation → Prop
  | [] | [_] => True
  | i :: j :: tail =>
    (∀ q, (i.step q).pc = q.pc + BitVec.ofNat 64 i.width) ∧ Straight (j :: tail)

theorem Fragment.block (n : Nat) (ops : List Operation) {block : List Site}
    (inside : ∀ i ∈ block, i ∈ sites l) (hit : block.map projectSite = located n ops)
    (linear : Straight ops) (pc : s.pc = base + BitVec.ofNat 64 n) :
    Fragment l base s ops := by
  induction ops generalizing block n s with
  | nil => exact .empty
  | cons i tail ih =>
    cases block with
    | nil => contradiction
    | cons site rest =>
      simp only [List.map_cons,located,List.cons.injEq,projectSite,Prod.mk.injEq] at hit
      rw [Fragment]
      refine ⟨⟨site,inside _ (by simp),by rw [hit.1.1,pc],hit.1.2⟩,?_⟩
      cases tail with
      | nil => exact .empty
      | cons j tail =>
        rw [Straight] at linear
        exact ih (s := i.step s) (n + i.width) (fun x h => inside x (List.mem_cons_of_mem _ h))
          hit.2 linear.2 (by rw [linear.1,pc,BitVec.add_assoc,BitVec.ofNat_add])

theorem Fragment.atIndex (l : LinkLayout) (index n : Nat) (ops : List Operation)
    (hit : (((sites l).drop index).take ops.length).map projectSite = located n ops)
    (linear : Straight ops) (pc : s.pc = base + BitVec.ofNat 64 n) :
    Fragment l base s ops :=
  .block n ops (fun _ h => List.mem_of_mem_drop (List.mem_of_mem_take h)) hit linear pc

theorem Fragment.extend (h : Fragment l base s xs) (index n : Nat) (ys : List Operation)
    (hit : (((sites l).drop index).take ys.length).map projectSite = located n ys)
    (linear : Straight ys) (pc : (execute xs s).pc = base + BitVec.ofNat 64 n) :
    Fragment l base s (xs ++ ys) :=
  h.append (.atIndex l index n ys hit linear pc)

theorem gate_fragment (l : LinkLayout) (pc : s.pc = base+68) :
    Fragment l base s (gateCode.map ordinary) :=
  .atIndex l 28 68 _ rfl ⟨fun _ => rfl,trivial⟩ pc

end Discv5.Step.RISCV64
