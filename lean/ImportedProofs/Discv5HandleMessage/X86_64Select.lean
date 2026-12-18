import ImportedProofs.Discv5HandleMessage.Handlers
import ImportedProofs.Discv5HandleMessage.X86_64LookupPost

namespace Discv5.HandleMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 420000

open SendMessage (Layout Word)
open Crypto.X86_64 (byteView byteView_read64)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : Cpu}

variable {d : SendMessage.Input} {id : ByteArray} {xs : List EthLib.Serialization.Rlp.Item}

theorem unsupported (entry : SaveEntry initial) (cur : Cursor initial 51 s)
    (label : s.regs.r13 = tag.toBitVec.zeroExtend 64)
    (valid : ∀ j, canonical (sitePC initial.rip j) = true)
    (selected : handler tag = none) :
    ∃ t trace, Replay initial.rip (continuation initial) s trace t ∧ trace.length ≤ 11 ∧
      trace = routeTrace initial.rip none ∧
      t = routeState initial.rip tag.toBitVec s none ∧
      t.mem = s.mem ∧ Cursor initial 71 t := by
  obtain ⟨route,pc⟩ := route_run (v := tag.toBitVec) entry cur label valid
  change handler ⟨tag.toBitVec⟩ = _ at selected
  rw [selected] at route pc
  exact ⟨_,_,route,route_bound _ _,rfl,rfl,rfl,pc⟩

private theorem route_frame (base : Address) (s : Cpu) (v : BitVec 8) (h : Handler) :
    let t := routeState base v s (some h)
    t.mem = s.mem ∧ t.regs.rsp = s.regs.rsp := by
  cases h <;> exact ⟨rfl,rfl⟩

private theorem push_scratch {m : Arm64.Memory} (back : Address)
    (prior : PacketEncode.SameBytes m (byteView s.mem) l.scratch)
    (sep : ∀ j < 8, ¬l.scratch.Contains (s.regs.rsp-8#64+BitVec.ofNat 64 j)) :
    PacketEncode.SameBytes m (byteView (s.push .q back).mem) l.scratch := by
  refine prior.trans ⟨prior.valid,?_⟩
  intro z hit
  apply (put_word l s.mem (s.regs.rsp-8#64) back).frame z hit
  rintro ⟨j,hj,rfl⟩
  exact sep j hj hit

theorem selected_handler {h : Handler} (entry : SaveEntry initial) (cur : Cursor initial 51 s)
    (label : s.regs.r13 = tag.toBitVec.zeroExtend 64)
    (valid : ∀ j, canonical (sitePC initial.rip j) = true)
    (work : s.regs.r15 = l.scratch.base)
    (selected : handler tag = some h)
    (data : Stored l (byteView s.mem) body id xs)
    (v : l.Valid d) (dest : canonical (childPC initial.rip (callee h)) = true)
    (sep : ∀ j < 8, ¬l.scratch.Contains (s.regs.rsp-8#64+BitVec.ofNat 64 j)) :
    ∃ t trace, Replay initial.rip (continuation initial) s trace t ∧ trace.length ≤ 12 ∧
      trace = routeTrace initial.rip (some h) ++ invokeTrace initial.rip s.regs.rsp h ∧
      t = invokeState initial.rip h (routeState initial.rip tag.toBitVec s (some h)) ∧
      t.regs.rdi = l.scratch.base ∧
      t.rip = childPC initial.rip (callee h) ∧ continuation t = sitePC initial.rip (resume h) ∧
      t.regs.rsp = s.regs.rsp-8#64 ∧
      t.mem = s.mem.writeSize .q (s.regs.rsp-8#64) (sitePC initial.rip (resume h)) ∧
      Stored l (byteView t.mem) body id xs := by
  obtain ⟨route,pc⟩ := route_run (v := tag.toBitVec) entry cur label valid
  change handler ⟨tag.toBitVec⟩ = _ at selected
  rw [selected] at route pc
  let u := routeState initial.rip tag.toBitVec s (some h)
  have call := invoke_run h entry pc dest
  obtain ⟨src,sp,loc⟩ := invoke_argument initial.rip tag.toBitVec h s
  have bound := route_bound initial.rip (some h)
  obtain ⟨memory,stack⟩ := route_frame initial.rip s tag.toBitVec h
  have link : continuation (invokeState initial.rip h u) = sitePC initial.rip (resume h) :=
    Bucket.X86_64.read_write_word u.mem (u.regs.rsp-8#64) _
  have push : (invokeState initial.rip h u).mem = s.mem.writeSize .q (s.regs.rsp-8#64) (sitePC initial.rip (resume h)) := by
    change u.mem.writeSize .q (u.regs.rsp-8#64) _ = _
    rw [show u.mem = _ from memory,show u.regs.rsp = _ from stack]
  refine ⟨_,_,route.append call,?_,by rw [stack],rfl,src.trans work,loc,link,sp,push,?_⟩
  · rw [List.length_append]
    change _ + 1 ≤ 12
    omega
  · apply data.preserve v
    rw [push]
    exact push_scratch (sitePC initial.rip (resume h)) (.refl _ v.scratch.1) sep

end Discv5.HandleMessage.X86_64
