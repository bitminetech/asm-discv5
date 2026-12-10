import Proofs.Discv5SetEndpointX86_64Execute

namespace Discv5.SetEndpoint.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 7000
set_option maxHeartbeats 3000000

theorem outputByte_agrees (outcome : Discv5.EntrySet.Outcome)
    (entry : Discv5.EntrySet.Entry) (left right : Nat → Nat → UInt8) (count slot off : Nat)
    (slotFit : slot < Discv5.EntrySet.capacity) (offFit : off < Discv5.EntrySet.slotSize)
    (same : ∀ i < Discv5.EntrySet.capacity, ∀ j < Discv5.EntrySet.slotSize, left i j = right i j) :
    Discv5.EntrySet.outputByte outcome entry left count slot off =
      Discv5.EntrySet.outputByte outcome entry right count slot off := by
  cases outcome with
  | full => exact same slot slotFit off offFit
  | replaced i =>
    by_cases h : slot = i
    · subst i
      simp [Discv5.EntrySet.outputByte,Discv5.EntrySet.overwriteByte,same slot slotFit off offFit]
    · simp [Discv5.EntrySet.outputByte,h,same slot slotFit off offFit]
  | inserted i =>
    by_cases h : slot = i
    · subst i
      simp [Discv5.EntrySet.outputByte,Discv5.EntrySet.overwriteByte,same slot slotFit off offFit]
    · by_cases shift : i < slot ∧ slot ≤ count
      · have fit : slot-1 < Discv5.EntrySet.capacity := by omega
        simp [Discv5.EntrySet.outputByte,h,shift,same (slot-1) fit off offFit]
      · simp [Discv5.EntrySet.outputByte,h,shift,same slot slotFit off offFit]

theorem firstLinked_frame {g : Grants} {initial before : Cpu} (entry : Entry g initial)
    {v6 : Bool} (start : StartIP initial before v6) : StackFrame initial (firstLinked initial before v6).mem := by
  cases v6
  · let v := ip4Setup initial before
    have vsp : v.regs.rsp = initial.regs.rsp-72#64 := (ip4_registers initial before).2.2.2.2.2.trans start.sp
    have vf : StackFrame initial v.mem := by simpa [v,ip4Setup,movePC] using start.frame
    exact StackFrame.linked entry vf vsp 18 (entrySetTarget initial.rip)
  · let v := ip6Setup initial before
    have vsp : v.regs.rsp = initial.regs.rsp-72#64 := (ip6_registers initial before).2.2.2.2.2.trans start.sp
    have vf : StackFrame initial v.mem := by simpa [v,ip6Setup,movePC] using start.frame
    exact StackFrame.linked entry vf vsp 30 (entrySetTarget initial.rip)

theorem first_raw {g : Grants} {initial before after : Cpu} {v6 : Bool}
    (entry : Entry g initial) (start : StartIP initial before v6) (ip : IPDone initial before after v6)
    (firstPtr : (firstLinked initial before v6).regs.rdi = initial.regs.rdi) :
    ∀ slot < Discv5.EntrySet.capacity, ∀ off < Discv5.EntrySet.slotSize,
      Discv5.EntrySet.X86_64.slotByte initial after.mem slot off =
        Discv5.EntrySet.outputByte (afterAddress initial v6).1 (addressRow initial v6)
          (Discv5.EntrySet.X86_64.slotByte initial initial.mem) (Discv5.EntrySet.X86_64.count initial) slot off := by
  let first := firstLinked initial before v6
  have ptr : first.regs.rdi = initial.regs.rdi := firstPtr
  have frame : StackFrame initial first.mem := firstLinked_frame entry start
  have count : Discv5.EntrySet.X86_64.count first = Discv5.EntrySet.X86_64.count initial := by
    have h := congrArg BitVec.toNat (frame.countWord entry)
    simpa [Discv5.EntrySet.X86_64.count,Discv5.EntrySet.X86_64.countAddress,
      Discv5.EntrySet.X86_64.stateAddress,ptr] using h
  have same (i : Nat) (fit : i < Discv5.EntrySet.capacity) (j : Nat)
      (inside : j < Discv5.EntrySet.slotSize) :
      Discv5.EntrySet.X86_64.slotByte first first.mem i j = Discv5.EntrySet.X86_64.slotByte initial initial.mem i j := by
    have base : Discv5.EntrySet.X86_64.slotByte first first.mem i j =
        Discv5.EntrySet.X86_64.slotByte initial first.mem i j := by
      simp [Discv5.EntrySet.X86_64.slotByte,Discv5.EntrySet.X86_64.slotAddress,
        Discv5.EntrySet.X86_64.entriesAddress,Discv5.EntrySet.X86_64.stateAddress,ptr]
    exact base.trans (frame.slotByte entry fit inside)
  intro slot fit off inside
  have result : Discv5.EntrySet.X86_64.Result first after := ip.result
  have bytes := result.2.2.2.1 slot fit off inside
  have outputBase : Discv5.EntrySet.X86_64.slotByte first after.mem slot off =
      Discv5.EntrySet.X86_64.slotByte initial after.mem slot off := by
    simp [Discv5.EntrySet.X86_64.slotByte,Discv5.EntrySet.X86_64.slotAddress,
      Discv5.EntrySet.X86_64.entriesAddress,Discv5.EntrySet.X86_64.stateAddress,ptr]
  have old : Discv5.EntrySet.X86_64.oldEntries first = Discv5.EntrySet.X86_64.oldEntries initial := ip.old
  have input : Discv5.EntrySet.X86_64.input first = addressRow initial v6 := ip.input
  rw [outputBase,old,input,count] at bytes
  exact bytes.trans (outputByte_agrees _ _ _ _ _ _ _ fit inside same)

theorem second_raw {g : Grants} {initial before after stored final : Cpu} {v6 : Bool}
    (entry : Entry g initial) (start : StartIP initial before v6) (ip : IPDone initial before after v6)
    (firstPtr : (firstLinked initial before v6).regs.rdi = initial.regs.rdi)
    (port : StoredPort initial before after stored v6) (udp : UDPDone initial stored final v6) :
    ∀ slot < Discv5.EntrySet.capacity, ∀ off < Discv5.EntrySet.slotSize,
      Discv5.EntrySet.X86_64.slotByte initial final.mem slot off =
        Discv5.EntrySet.outputByte (afterEndpoint initial v6).1 (portRow initial v6)
          (fun i j => Discv5.EntrySet.outputByte (afterAddress initial v6).1 (addressRow initial v6)
            (Discv5.EntrySet.X86_64.slotByte initial initial.mem) (Discv5.EntrySet.X86_64.count initial) i j)
          (afterAddress initial v6).2.length slot off := by
  let u := secondLinked initial stored
  have ptr : u.regs.rdi = initial.regs.rdi := by
    simp [u,secondLinked,linked,secondSetup,movePC,Regs.set,port.state]
  have tableSame : ∀ a, (table initial).Contains a → u.mem.read a = after.mem.read a := by
    intro a hit
    exact (second_linked_table_same entry port.sp a hit).trans (port.table a hit)
  have count : Discv5.EntrySet.X86_64.count u = (afterAddress initial v6).2.length := by
    have h := congrArg List.length udp.old
    simpa [Discv5.EntrySet.X86_64.oldEntries,Discv5.EntrySet.X86_64.entries] using h
  have same (i : Nat) (fit : i < Discv5.EntrySet.capacity) (j : Nat)
      (inside : j < Discv5.EntrySet.slotSize) :
      Discv5.EntrySet.X86_64.slotByte u u.mem i j =
        Discv5.EntrySet.outputByte (afterAddress initial v6).1 (addressRow initial v6)
          (Discv5.EntrySet.X86_64.slotByte initial initial.mem) (Discv5.EntrySet.X86_64.count initial) i j := by
    have base : Discv5.EntrySet.X86_64.slotByte u u.mem i j =
        Discv5.EntrySet.X86_64.slotByte initial u.mem i j := by
      simp [Discv5.EntrySet.X86_64.slotByte,Discv5.EntrySet.X86_64.slotAddress,
        Discv5.EntrySet.X86_64.entriesAddress,Discv5.EntrySet.X86_64.stateAddress,ptr]
    exact base.trans ((table_slot_byte_same entry tableSame fit inside).trans (first_raw entry start ip firstPtr i fit j inside))
  intro slot fit off inside
  have result : Discv5.EntrySet.X86_64.Result u final := udp.result
  have bytes := result.2.2.2.1 slot fit off inside
  have outputBase : Discv5.EntrySet.X86_64.slotByte u final.mem slot off =
      Discv5.EntrySet.X86_64.slotByte initial final.mem slot off := by
    simp [Discv5.EntrySet.X86_64.slotByte,Discv5.EntrySet.X86_64.slotAddress,
      Discv5.EntrySet.X86_64.entriesAddress,Discv5.EntrySet.X86_64.stateAddress,ptr]
  have old : Discv5.EntrySet.X86_64.oldEntries u = (afterAddress initial v6).2 := udp.old
  have input : Discv5.EntrySet.X86_64.input u = portRow initial v6 := port.input
  rw [outputBase,old,input,count] at bytes
  exact bytes.trans (outputByte_agrees _ _ _ _ _ _ _ fit inside same)

end Discv5.SetEndpoint.X86_64
