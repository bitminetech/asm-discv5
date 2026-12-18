import Proofs.Discv5HandleMessageARM64Saved
import ImportedProofs.Discv5HandleMessage.ARM64ParserFrame

namespace Discv5.HandleMessage.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 450000

open SendMessage (Layout Word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : State}


open PacketEncode.ARM64 (fixedRegs)
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (stack pushed slot offset_in read_from_byte_grants)
variable {code : Address → Prop} {t : State}

theorem restore_frame (entry : SaveEntry initial)
    (loaded : ImageLoaded initial.pc s.mem)
    (same : SameBytes (spilled initial) s.mem ⟨(stack initial).base,96⟩)
    (read : ∀ a, (stack initial).Contains a → s.mem.canRead a 1 = true) :
    SavedFrame initial s.mem := by
  refine ⟨loaded,fun k hk => same.word (8*k) (by change 8*k+8 ≤ 96; omega),?_⟩
  intro k hk
  apply read_from_byte_grants
  intro j hj
  apply read
  rw [slot,BitVec.add_assoc,← BitVec.ofNat_add]
  exact offset_in (stack_valid entry) (by change 8*k+j < 96; omega)


theorem leave (entry : SaveEntry initial)
    (cursor : Cursor initial 82 t)
    (sp : t.sp = (stack initial).base) (fixed : fixedRegs t = fixedRegs initial)
    (held : Shield code (pushed initial 6).mem t.mem)
    (cover : ∀ q, (stack initial).Contains q → code q)
    (read : ∀ q, (stack initial).Contains q → t.mem.canRead q 1 = true) :
    ∃ v, Replay initial.pc (continuation initial) t (finishTrace initial) v ∧
      v.mem = t.mem ∧ OnPing.ARM64.Returned initial v := by
  have saved : SameBytes (pushed initial 6).mem t.mem ⟨(stack initial).base,96⟩ :=
    ⟨stack_valid entry,fun q hit => held.byte q (cover q hit)⟩
  have eq : (pushed initial 6).mem = spilled initial := by
    unfold spilled privateSP
    exact (setup_cursor initial).2.2.1
  rw [eq] at saved
  have restore := restore_frame (s := t) entry cursor.image saved read
  have atEnd : AfterCursor initial 82 t := ⟨cursor.pc,cursor.live,restore,sp⟩
  obtain ⟨v,path,pc,sp',live,mem,_,regs,r18,machine⟩ := finish entry atEnd
  have platform' := PacketEncode.ARM64.platform_of_kept machine r18
  exact ⟨v,path,mem,pc,sp',live,regs,platform'.trans fixed⟩

end Discv5.HandleMessage.ARM64
