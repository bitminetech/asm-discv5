import Proofs.Discv5ShellReceiveMacOSX86AllocatedStage

namespace Discv5.ShellReceive.MacOS.X86_64

variable {watch : BitVec 64 → Prop}

open X86
open Discv5.Action.X86_64 (Access)
open Discv5.Bucket.X86_64 (continuation)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

variable {s t u v : Cpu} {api base stop : Val} {c : ClockReply} {exports : String → Val}
    {xs ys : List Access} {actions : List Action}

open Discv5.ShellReceive.MacOS.Imports

namespace Timer

variable {pc : Nat} {op : Service} {site : Site pc op} {arg : NativeRequest}
    {abi : NativeVolatile} {r : Return} {l : Loader} {p : ProcessView}

open Discv5.ShellReceive.MacOSQueue (Queue CancelState)


variable {process : ProcessView} {p x y : Val} {old : CancelState} {q : Queue} {size : Nat}

variable {fd : Val} {bytes : Nat → BitVec 8}

theorem bitmap_word (ptr : u.regs.rax = p) (index : u.regs.rcx = fd) (bound : fd.toNat < 2^31) :
    bitWordAddress u bitsetBase .rcx (u.rip+3) = p + BitVec.ofNat 64 (4*(fd.toNat/32)) := by
  have sign : u.regs.rcx.getLsbD 31 = false := by
    rw [index,BitVec.getLsbD,Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt bound];rfl
  have address := (descriptor_addresses u sign).2
  rw [index,trunc_fd bound,ptr] at address
  exact address

theorem mark_bit_stage {off : Nat} (a : Layout s process) (b : SetSpace s process p x y)
    (h : At s exports u pc) (site : MarkAt pc off) (ptr : u.regs.rax = p)
    (read : u.mem.readSize .d (sp s + BitVec.ofNat 64 off) = fd)
    (bound : fd.toNat < 2^31) (inside : fd.toNat/8 < bitmapBytes x y)
    (data : ContainsBytes p x y u.mem bytes) (current : LoadedAt s u exports l)
    (area : LoadArea watch s process) (heap : BitmapArea watch s process p x y)
    (fit : off+4 ≤ 216) :
    ∃ tr v, tr.length = 2 ∧ Segment s.rip (continuation s) u tr v ∧ At s exports v (pc+10) ∧
      OnSet p x y u.mem v.mem ∧ v.regs.rax = p ∧ v.regs.r13 = u.regs.r13 ∧
      v.regs.r14 = u.regs.r14 ∧ v.regs.r15 = u.regs.r15 ∧
      ContainsBytes p x y v.mem (fun i => bytes i ||| descriptorMaskByte fd.toNat i) ∧
      Stage watch s exports u v l l 2 [] := by
  have load := h.retire a.outside site.load site.first _ site.field
  rw [stack_load32 _ _ _ _ h.live,show u.regs.rsp = sp s from h.stack,read,trunc_fd bound] at load
  let w := {u with rip := u.rip+7,regs := u.regs.set .rcx fd}
  have f : Pure u w 7 (u.regs.set .rcx fd) := ⟨h.live,rfl,rfl,rfl,rfl⟩
  have point := f.advance h rfl rfl rfl
  have op := point.retire a.outside site.set site.second _ site.mark
  obtain ⟨addr,idx⟩ := index_effect (u := w) ptr rfl bound
  have grant : canonical (byteAddress w) = true := by rw [addr];exact b.canonicalByte _ inside
  let v := step (bitsetAccess .bts) w
  obtain ⟨mem,regs,dest⟩ := bts_effect w point.live grant
  obtain ⟨live,df⟩ := bts_live w point.live grant
  rw [addr,idx,mark_store] at mem
  have store : v.mem = markByte p fd u.mem := mem
  obtain ⟨delta,result⟩ := mark_effect b data inside
  rw [← store] at delta result
  have safe : Protect s exports w.mem v.mem := b.protect delta
  have context := safe.context point.toContext live df
    (congrArg Regs.rsp regs) (congrArg Regs.rbx regs) (congrArg Regs.r12 regs)
  have endAt : v.rip = s.rip + BitVec.ofNat 64 (pc+10) := by
    rw [show v.rip = _ from dest,point.site,BitVec.ofNat_add,BitVec.ofNat_add,
      BitVec.add_assoc,BitVec.add_assoc];rfl
  have stage : Stage watch s exports u v l l 2 [] := by
    refine Stage.segment (load.append op) current
      (current.bitmap heap (fun a ha => delta a ha.2)) area ?_
    intro addr m o j
    simp only [List.mem_append,List.mem_singleton] at j
    rcases j with rfl|rfl
    · have frame : ApartBytes u.regs.rsp addr 216 := by rw [h.stack];exact (area.data _ m).2.1
      simp [observe,atStack,Ea.addr,Ea.offset,Regs.get,Size.bytes]
      exact DataApart.load (part_frame frame off 4 fit)
    · have word := bitmap_word (u := w) (fd := fd) ptr rfl bound
      have size : 4*(fd.toNat/32)+4 ≤ bitmapBytes x y := by
        unfold bitmapBytes at *
        omega
      have sep := part_frame (heap.data addr m) _ 4 size
      rw [← word] at sep
      exact ⟨fun _ _ eq => by cases eq;exact sep,fun _ _ eq => by cases eq;exact sep⟩
  refine ⟨_,v,rfl,load.append op,⟨context,endAt⟩,delta,?_,?_,?_,?_,result,stage⟩
  · rw [show v.regs = _ from regs];exact ptr
  all_goals rw [show v.regs = _ from regs];rfl

end Timer

end Discv5.ShellReceive.MacOS.X86_64
