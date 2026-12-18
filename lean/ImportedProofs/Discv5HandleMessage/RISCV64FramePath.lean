import ImportedProofs.Discv5HandleMessage.RISCV64Covered

namespace Discv5.HandleMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 350000

open SendMessage (Layout Word)
open PacketEncode.RISCV64 (ramView view_word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {p : Placement} {base stop : Address} {s : Machine}


open PacketEncode.RISCV64 (fixedRegs)
variable {code : Address → Prop} {d : SendMessage.Input} {t u : Machine}
  {q : Word} {id : ByteArray}

structure Framed (p : Placement) (l : Layout) (code : Word → Prop) (s t : Machine) : Prop where
  data : Retained l (ramView p s) (ramView p t)
  protectedBytes : Shield code (ramView p s) (ramView p t)
  stack : t.regs.get? .x2 = s.regs.get? .x2
  fixed : fixedRegs t = fixedRegs s

theorem Framed.trans (a : Framed p l code s t) (b : Framed p l code t u) :
    Framed p l code s u :=
  ⟨a.data.trans b.data,a.protectedBytes.trans b.protectedBytes,b.stack.trans a.stack,
    b.fixed.trans a.fixed⟩

theorem body_framed {xs : List Copy.RISCV64.Access}
    (v : l.Valid d) (free : ∀ q, code q → ¬l.scratch.Contains q)
    (unique : Reply.RISCV64.Unique p l code)
    (length : OnPong.RISCV64.Contiguous p ((encodedArea l).base+16#64))
    (cap : OnPong.RISCV64.Contiguous p (encodedArea l).base)
    (off : OnPong.RISCV64.Contiguous p ((encodedArea l).base+8#64))
    (input : Incoming l (ramView p s) plaintext offset)
    (split : plaintext.data.toList = tag :: body.data.toList) (pos : 0 < body.size)
    (keep : Retained l (ramView p s) (ramView p t))
    (stack : t.regs.get? .x2 = s.regs.get? .x2)
    (path : let b := beginState base l (body.size+1) offset tag s
            let u := fillState p base (encodedArea l).base (BitVec.ofNat 64 body.size) (inputStart l offset) (BitVec.ofNat 64 (body.size+1)) b
            Transferred p base l code ((encodedArea l).base+24) (inputStart l offset+1) body.size (moveCall base 37 u) t xs) :
    Framed p l code s t := by
  obtain ⟨prior,first⟩ := body_frame_setup (base := base) (s := s) body offset tag v free unique length cap off
  obtain ⟨after,second⟩ := transfer_frame free (body_ranges v input split pos)
    path
  exact ⟨keep,prior.trans after,stack,second.trans first⟩

theorem id_framed {xs : List Copy.RISCV64.Access}
    (v : l.Valid d) (free : ∀ q, code q → ¬l.scratch.Contains q)
    (unique : Reply.RISCV64.Unique p l code)
    (high : OnPong.RISCV64.Contiguous p (l.scratch.base+72#64))
    (low : OnPong.RISCV64.Contiguous p (l.scratch.base+64#64))
    (input : Identifier l (ramView p s) q body id)
    (size : body.size ≤ 1279) (small : id.size ≤ 8)
    (keep : Retained l (ramView p s) (ramView p t))
    (stack : t.regs.get? .x2 = s.regs.get? .x2)
    (path : let b := blankState p base l.scratch.base (BitVec.ofNat 64 id.size) s
            let u := addressState base l.scratch.base (BitVec.ofNat 64 id.size) (OnPong.start (ramView p s) q) b
            Transferred p base l code (l.scratch.base+64) (OnPong.addr l (ramView p s) q) id.size (moveCall base 75 u) t xs) :
    Framed p l code s t := by
  obtain ⟨prior,first⟩ := id_frame_setup (base := base) (s := s) id q v free unique high low
  obtain ⟨after,second⟩ := transfer_frame free (id_ranges v input size small)
    path
  exact ⟨keep,prior.trans after,stack,second.trans first⟩

theorem field_framed (same : u.mem = (lookupState base l s).mem)
    (keep : Retained l (ramView p s) (ramView p u)) (regs : Carried s u) :
    Framed p l code s u := by
  refine ⟨keep,?_,regs.sp,regs.fixed⟩
  constructor
  intro q _
  simp only [ramView,view,same]
  rfl

end Discv5.HandleMessage.RISCV64
