import ImportedProofs.Discv5HandleMessage.Directory
import ImportedProofs.Discv5HandleMessage.X86_64Parse

namespace Discv5.HandleMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 360000

open SendMessage (Layout Word)
open Crypto.X86_64 (byteView byteView_read64)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : Cpu}


open PacketEncode.X86_64 (fixedRegs)
variable {m : Arm64.Memory} {d : SendMessage.Input} {id : ByteArray}
  {xs : List EthLib.Serialization.Rlp.Item} {b : Directory} {sp : Address}

private theorem handler_frame (base : Address) (v : BitVec 8) (s : Cpu) (h : Handler) :
    let t := invokeState base h (routeState base v s (some h))
    t.regs.rsp = s.regs.rsp-8#64 ∧ fixedRegs t = fixedRegs s ∧ t.ms = s.ms := by
  cases h <;> exact ⟨rfl,rfl,rfl⟩

theorem handoff {h : Handler} (entry : SaveEntry initial) (cur : Cursor initial 51 s)
    (held : Tagged l tag s)
    (valid : ∀ j, canonical (sitePC initial.rip j) = true)
    (selected : handler tag = some h)
    (data : Stored l (byteView s.mem) body id xs)
    (prior : Retained l m (byteView s.mem))
    (v : (childLayout l sp).Valid d) (reply : l.origin = .reply)
    (source : Needs (childLayout l sp) m d b id xs h)
    {d₀ : SendMessage.Input} (outer : l.Valid d₀)
    (dest : canonical (childPC initial.rip (callee h)) = true)
    (sep : ∀ j < 8, ¬l.scratch.Contains (s.regs.rsp-8#64+BitVec.ofNat 64 j))
    (outside : ∀ j < 8, ¬ProtectedByte l (s.regs.rsp-8#64+BitVec.ofNat 64 j)) :
    let t := invokeState initial.rip h (routeState initial.rip tag.toBitVec s (some h))
    ∃ trace, Replay initial.rip (continuation initial) s trace t ∧ trace.length ≤ 12 ∧
      trace = routeTrace initial.rip (some h) ++ invokeTrace initial.rip s.regs.rsp h ∧
      t.regs.rdi = l.scratch.base ∧
      t.rip = childPC initial.rip (callee h) ∧ continuation t = sitePC initial.rip (resume h) ∧
      t.regs.rsp = s.regs.rsp-8#64 ∧ fixedRegs t = fixedRegs s ∧
      t.ms = none ∧
      Retained l m (byteView t.mem) ∧ Stored (childLayout l sp) (byteView t.mem) body id xs ∧
      Supplied (childLayout l sp) m (byteView t.mem) d b id xs h := by
  obtain ⟨t,trace,path,bound,exactTrace,state,arg,pc,link,_,frame,stored⟩ :=
    selected_handler entry cur held.label valid held.work selected data outer dest sep
  have keep : Retained l m (byteView t.mem) := by
    rw [frame]
    exact prior.trans (hold_link outer s.mem _ _ outside)
  have ok := supply v reply source (keep.child sp) (stored.child sp)
  subst t
  obtain ⟨stack,fixed,live⟩ := handler_frame initial.rip tag.toBitVec s h
  exact ⟨trace,path,bound,exactTrace,arg,pc,link,stack,fixed,live.trans cur.live,keep,stored.child sp,ok⟩

end Discv5.HandleMessage.X86_64
