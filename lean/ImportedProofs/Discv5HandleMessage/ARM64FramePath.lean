import ImportedProofs.Discv5HandleMessage.ARM64Covered

namespace Discv5.HandleMessage.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 350000

open SendMessage (Layout Word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : State}


open PacketEncode.ARM64 (fixedRegs)
variable {code : Address → Prop} {d : SendMessage.Input} {t u : State}
  {q : Word} {id : ByteArray} {base : Address}

structure Framed (l : Layout) (code : Word → Prop) (s t : State) : Prop where
  data : Retained l s.mem t.mem
  protectedBytes : Shield code s.mem t.mem
  stack : t.sp = s.sp
  fixed : fixedRegs t = fixedRegs s

theorem Framed.trans (a : Framed l code s t) (b : Framed l code t u) :
    Framed l code s u :=
  ⟨a.data.trans b.data,a.protectedBytes.trans b.protectedBytes,b.stack.trans a.stack,
    b.fixed.trans a.fixed⟩

theorem body_framed {xs : List Copy.ARM64.Observation}
    (v : l.Valid d) (free : ∀ q, code q → ¬l.scratch.Contains q)
    (input : Incoming l s.mem plaintext offset)
    (split : plaintext.data.toList = tag :: body.data.toList) (pos : 0 < body.size)
    (keep : Retained l s.mem t.mem)
    (stack : t.sp = s.sp)
    (path : let b := beginState base (body.size+1) offset tag s
            let u := fillState base (encodedArea l).base (BitVec.ofNat 64 body.size) b
            Transferred l code ((encodedArea l).base+24) (inputStart l offset+1) body.size (moveCall base 28 u) t xs) :
    Framed l code s t := by
  obtain ⟨prior,first⟩ := body_frame_setup (base := base) (s := s) body offset tag v free
  obtain ⟨after,second⟩ := transfer_frame free (body_ranges v input split pos)
    path
  exact ⟨keep,prior.trans after,stack,second.trans first⟩

theorem id_framed {xs : List Copy.ARM64.Observation}
    (v : l.Valid d) (free : ∀ q, code q → ¬l.scratch.Contains q)
    (input : Identifier l s.mem q body id)
    (size : body.size ≤ 1279) (small : id.size ≤ 8)
    (keep : Retained l s.mem t.mem)
    (stack : t.sp = s.sp)
    (path : let b := blankState base l.scratch.base (BitVec.ofNat 64 id.size) s
            let u := addressState base (OnPong.start s.mem q) b
            Transferred l code (l.scratch.base+64) (OnPong.addr l s.mem q) id.size (moveCall base 62 u) t xs) :
    Framed l code s t := by
  obtain ⟨prior,first⟩ := id_frame_setup (base := base) (s := s) id q v free
  obtain ⟨after,second⟩ := transfer_frame free (id_ranges v input size small)
    path
  exact ⟨keep,prior.trans after,stack,second.trans first⟩

theorem field_framed (same : u.mem = (lookupState base s).mem)
    (keep : Retained l s.mem u.mem) (regs : Carried s u) :
    Framed l code s u := by
  refine ⟨keep,?_,regs.sp,regs.fixed⟩
  rw [same]
  exact ⟨fun _ _ => rfl⟩

end Discv5.HandleMessage.ARM64
