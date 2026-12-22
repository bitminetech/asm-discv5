import ImportedProofs.Secp256k1Sign.StepKeyFetchRISCV64
import ImportedProofs.Secp256k1Sign.InitGlobalFrontRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Zero.ARM64 (Within)
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : CPU}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Discv5.LogDistance.RISCV64 (Site)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word}

open Discv5.Init.RISCV64 (Globals preserves step_keeps)

def untouched (r : Reg) : Operation → Bool
  | .core (.core (.core (.scalar i))) => preserves r i
  | .core (.core (.core (.sub d ..))) | .core (.core (.core (.jal d ..))) => d != r
  | _ => false

def fixedSite (site : Site) : Bool :=
  match aesInstruction (site.encoding.width,site.instr) with
  | none => false
  | some op => untouched 3 op && untouched 4 op

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem fixed_sites (l : LinkLayout) : (sites l).all fixedSite = true := by
  cases l <;> decide +kernel

theorem untouched_kept (s : CPU) (r : Reg) (op : Operation) (h : untouched r op) :
    (op.step s).reg r = s.reg r := by
  by_cases z : r = 0
  · subst r; rfl
  unfold untouched at h
  split at h
  · exact step_keeps s r _ h
  · simp only [bne_iff_ne] at h
    simp only [Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,reg_put]
    rw [if_neg z,if_neg (Ne.symm h)]
    rfl
  · simp only [bne_iff_ne] at h
    rename_i d rel
    change (s.put d (s.pc+4)).reg r = s.reg r
    rw [reg_put,if_neg z,if_neg (Ne.symm h)]
  · contradiction

theorem Fragment.globals {ops} (f : Fragment l base s ops) :
    Globals s (execute ops s) := by
  induction ops generalizing s with
  | nil => exact fun _ _ => rfl
  | cons op ops ih =>
    obtain ⟨⟨site,mem,_,proj⟩,tail⟩ := f
    have check := List.all_eq_true.mp (fixed_sites l) site mem
    simp only [fixedSite,proj,Bool.and_eq_true] at check
    have first : Globals s (op.step s) := by
      intro r hr
      apply untouched_kept
      rcases hr with rfl | rfl
      · exact check.1
      · exact check.2
    exact first.trans (ih tail)

theorem Run.globals {ops} (h : Run l base s ops t) : Globals s t := by
  rw [← h.result]
  exact h.path.globals

theorem entry_globals (l : LinkLayout) (e : Edge) (base : Word) (s : CPU) :
    Globals s (entryState l e base s) := by
  intro r hr
  rcases hr with rfl | rfl <;> simp [entryState,CPU.reg,CPU.put]

end Discv5.Step.RISCV64
