import Proofs.Discv5SetEndpointX86_64ChildReady
import Equal.Discv5EntrySetX86_64

namespace Discv5.SetEndpoint.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 7000
set_option maxHeartbeats 3000000

/-- The IPv4 path invokes the actual registered entry-set contract. -/
theorem ip4_first_call {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial.rip 13 s) (frame : StackFrame initial s.mem)
    (sp : s.regs.rsp = initial.regs.rsp-72#64)
    (state : s.regs.rbx = initial.regs.rdi) (endpoint : s.regs.rbp = initial.regs.rsi)
    (direction : s.flags.df = false) :
    ∃ (t : Cpu) (child : List Discv5.EntrySet.X86_64.Event), Replay g initial.rip (continuation initial) s
      ([13,14,15,16,17].map (marked initial.rip) ++
       [.caller ⟨sitePC initial.rip 18,5,none,some (s.regs.rsp-8#64,8)⟩] ++ child.map Event.entrySet) t ∧
      Discv5.EntrySet.X86_64.Result
        (linked (ip4Setup initial s) initial.rip 18 (entrySetTarget initial.rip)) t ∧
      t.rip = sitePC initial.rip 18 + 5#64 ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp ∧
      child.length ≤ 6500 ∧
      t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp ∧
      t.regs.r12 = s.regs.r12 ∧ t.regs.r13 = s.regs.r13 ∧
      t.regs.r14 = s.regs.r14 ∧ t.regs.r15 = s.regs.r15 ∧ t.flags.df = s.flags.df ∧
      Discv5.EntrySet.X86_64.Completed
        (linked (ip4Setup initial s) initial.rip 18 (entrySetTarget initial.rip)) t child := by
  obtain ⟨setup,atCall⟩ := ip4_setup entry cursor
  have ready := ip4_first_child_ready entry cursor frame sp state endpoint direction
  obtain ⟨t,child,path,result,ret,live,restored,bound,native⟩ :=
    call_entry _root_.X86_64.discv5_entry_set.equal entry atCall (by simp [EntryCall]) ready
  have abi := _root_.X86_64.discv5_entry_set.equal.abi g _ t child ready native
  have effects := _root_.X86_64.discv5_entry_set.equal.effects g _ t child ready native
  refine ⟨t,child,?_,result,ret,live,?_,bound,?_⟩
  · simpa [ip4_registers] using setup.append path
  · simpa [ip4_registers] using restored
  · simpa [linked,ip4Setup,movePC,Regs.set, and_assoc] using
      And.intro (And.intro abi.2.2.2 effects.1) native

/-- The IPv6 path invokes the same contract with its own literal and address loan. -/
theorem ip6_first_call {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial.rip 25 s) (frame : StackFrame initial s.mem)
    (sp : s.regs.rsp = initial.regs.rsp-72#64)
    (state : s.regs.rbx = initial.regs.rdi) (endpoint : s.regs.rbp = initial.regs.rsi)
    (direction : s.flags.df = false) :
    ∃ (t : Cpu) (child : List Discv5.EntrySet.X86_64.Event), Replay g initial.rip (continuation initial) s
      ([25,26,27,28,29].map (marked initial.rip) ++
       [.caller ⟨sitePC initial.rip 30,5,none,some (s.regs.rsp-8#64,8)⟩] ++ child.map Event.entrySet) t ∧
      Discv5.EntrySet.X86_64.Result
        (linked (ip6Setup initial s) initial.rip 30 (entrySetTarget initial.rip)) t ∧
      t.rip = sitePC initial.rip 30 + 5#64 ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp ∧
      child.length ≤ 6500 ∧
      t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp ∧
      t.regs.r12 = s.regs.r12 ∧ t.regs.r13 = s.regs.r13 ∧
      t.regs.r14 = s.regs.r14 ∧ t.regs.r15 = s.regs.r15 ∧ t.flags.df = s.flags.df ∧
      Discv5.EntrySet.X86_64.Completed
        (linked (ip6Setup initial s) initial.rip 30 (entrySetTarget initial.rip)) t child := by
  obtain ⟨setup,atCall⟩ := ip6_setup entry cursor
  have ready := ip6_first_child_ready entry cursor frame sp state endpoint direction
  obtain ⟨t,child,path,result,ret,live,restored,bound,native⟩ :=
    call_entry _root_.X86_64.discv5_entry_set.equal entry atCall (by simp [EntryCall]) ready
  have abi := _root_.X86_64.discv5_entry_set.equal.abi g _ t child ready native
  have effects := _root_.X86_64.discv5_entry_set.equal.effects g _ t child ready native
  refine ⟨t,child,?_,result,ret,live,?_,bound,?_⟩
  · simpa [ip6_registers] using setup.append path
  · simpa [ip6_registers] using restored
  · simpa [linked,ip6Setup,movePC,Regs.set, and_assoc] using
      And.intro (And.intro abi.2.2.2 effects.1) native

/-- The first child can modify only its nested stack and the shared table. -/
theorem first_child_frame {initial u t : Cpu}
    (frame : StackFrame initial u.mem)
    (sp : u.regs.rsp = initial.regs.rsp-80#64)
    (tableEq : Discv5.EntrySet.X86_64.table u = table initial)
    (result : Discv5.EntrySet.X86_64.Result u t) :
    ∀ a, ¬(stack initial).Contains a → ¬(table initial).Contains a →
      t.mem.read a = initial.mem.read a := by
  intro a noStack noTable
  have outside := result.2.2.2.2 a (fun hit => noStack (child_stack_subset sp a hit))
    (by rwa [tableEq])
  exact outside.trans (frame a noStack)

theorem caller_image_after_first {g : Grants} {initial t : Cpu} (entry : Entry g initial)
    (frame : ∀ a, ¬(stack initial).Contains a → ¬(table initial).Contains a →
      t.mem.read a = initial.mem.read a) : ImageLoaded initial.rip t.mem := by
  have equal : memoryImage initial.rip t.mem = memoryImage initial.rip initial.mem := by
    unfold memoryImage
    apply List.map_congr_left
    intro j hj
    have inside := Discv5.Bucket.X86_64.offset_in
      (entry.textValid (callerCode initial) (by simp [codeRegions])) (List.mem_range.mp hj)
    exact congrArg UInt8.ofBitVec (frame _
      (fun h => entry.stackApart (callerCode initial) (by simp [codeRegions]) _ h inside)
      (fun h => entry.tableApart (callerCode initial) (by simp [codeRegions]) _ h inside))
  exact equal.trans entry.callerImage

theorem store_image_after_first {g : Grants} {initial t : Cpu} (entry : Entry g initial)
    (frame : ∀ a, ¬(stack initial).Contains a → ¬(table initial).Contains a →
      t.mem.read a = initial.mem.read a) :
    Discv5.StoreBE.X86_64.ImageLoaded (storeBETarget initial.rip) t.mem := by
  have equal : Discv5.StoreBE.X86_64.memoryImage (storeBETarget initial.rip) t.mem =
      Discv5.StoreBE.X86_64.memoryImage (storeBETarget initial.rip) initial.mem := by
    unfold Discv5.StoreBE.X86_64.memoryImage
    apply List.map_congr_left
    intro j hj
    have inside := Discv5.Bucket.X86_64.offset_in
      (entry.textValid (storeCode initial) (by simp [codeRegions])) (List.mem_range.mp hj)
    exact congrArg UInt8.ofBitVec (frame _
      (fun h => entry.stackApart (storeCode initial) (by simp [codeRegions]) _ h inside)
      (fun h => entry.tableApart (storeCode initial) (by simp [codeRegions]) _ h inside))
  exact equal.trans entry.storeImage

end Discv5.SetEndpoint.X86_64
