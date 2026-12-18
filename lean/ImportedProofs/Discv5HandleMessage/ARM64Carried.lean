import ImportedProofs.Discv5HandleMessage.ARM64IdCopy

namespace Discv5.HandleMessage.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 225000

open SendMessage (Layout Word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : State}


open PacketEncode.ARM64 (fixedRegs)
open OnPong.ARM64 (Returned)
variable {t u : State} {base : Address} {q v w : Address}

structure Carried (s t : State) : Prop where
  work : t.readReg64 (.gpr 28) = s.readReg64 (.gpr 28)
  label : t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22)
  sp : t.sp = s.sp
  fixed : fixedRegs t = fixedRegs s

theorem Carried.trans (h : Carried s t) (k : Carried t u) : Carried s u :=
  ⟨k.work.trans h.work,k.label.trans h.label,k.sp.trans h.sp,k.fixed.trans h.fixed⟩

theorem Carried.tagged (h : Carried s t) (a : Tagged l tag s) : Tagged l tag t :=
  ⟨h.work.trans a.work,h.label.trans a.label⟩

theorem root_carried
    (state : t = (decodeFailedState base v s) ∨ t = rootState base 1#64 (decodeFailedState base v s) ∨
      t = rootState base 2#64 (decodeFailedState base v s)) : Carried s t := by
  rcases state with rfl | rfl | rfl <;>
    exact ⟨rfl,rfl,rfl,rfl⟩

theorem field_carried
    (state : t = missingIdState base q s ∨ t = kindState base q 2#64 s ∨
      t = checkSizeState base w (kindState base q 1#64 s)) : Carried s t := by
  rcases state with rfl | rfl | rfl <;>
    exact ⟨rfl,rfl,rfl,rfl⟩

theorem after_call {dest back : Address}
    (ret : Returned ((s.writeReg64 .lr back).setPC dest) t) :
    t.pc = back ∧ t.status = .Running ∧ Carried s t := by
  exact ⟨ret.pc,ret.running,ret.saved 28 (by decide) (by decide),
    ret.saved 22 (by decide) (by decide),ret.sp,ret.fixed⟩

theorem lookup_carried (ret : Returned (lookupState base s) t) : Carried s t := by
  have prep : Carried s (fieldArgsState base s) := by
    exact ⟨rfl,rfl,rfl,rfl⟩
  exact prep.trans (after_call (s := fieldArgsState base s) ret).2.2

theorem decoder_carried {pl : Rlp.Baseline.Placement}
    (ret : Returned (decodeCall base pl (enterState base l s)) t) :
    t.pc = sitePC base 34 ∧ t.status = .Running ∧ Carried s t := by
  have prep : Carried s (enterState base l s) := by
    exact ⟨rfl,rfl,rfl,rfl⟩
  obtain ⟨pc,live,post⟩ := after_call (s := enterState base l s) ret
  exact ⟨pc,live,prep.trans post⟩

end Discv5.HandleMessage.ARM64
