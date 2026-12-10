import Models.Discv5SetEndpointRISCV64Guarantees
import Proofs.Discv5SetEndpointRISCV64ChildBounds

namespace Discv5.SetEndpoint.RISCV64
open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement)

theorem entry_child_granted {p : Placement} {initial s t : Machine} {base : Address}
    {trace : List Discv5.EntrySet.RISCV64.Access}
    (ready : Discv5.EntrySet.RISCV64.Entry p s (entrySetPC base))
    (done : Discv5.EntrySet.RISCV64.Completed (entrySetPC base) s t trace)
    (text : ∀ a, Discv5.EntrySet.RISCV64.Text (entrySetPC base) a → Text base a)
    (read : ∀ a, Discv5.EntrySet.RISCV64.Readable s a → Readable initial base a)
    (write : ∀ a, Discv5.EntrySet.RISCV64.Writable s a → Writable initial a) :
    ∀ e ∈ trace, EntryChildGranted p initial base e := by
  intro e member
  have granted := (_root_.RISCV64.discv5_entry_set.equal.memorySafety p s (entrySetPC base) t trace ready done).1 e member
  refine ⟨?_,?_,?_⟩
  · intro g hg i hi
    have h := granted.1 g hg i hi
    exact ⟨text _ h.1,h.2⟩
  · intro a n event i hi
    have h := granted.2.1 a n event i hi
    exact ⟨read _ h.1,h.2⟩
  · intro a n event i hi
    have h := granted.2.2 a n event i hi
    exact ⟨write _ h.1,h.2⟩

theorem ipv4_entry_child_granted {p : Placement} {s u t : Machine} {base : Address}
    {trace : List Discv5.EntrySet.RISCV64.Access} (entry : Entry p s base)
    (sp : u.regs.get? .x2 = some (localStack s).base)
    (state : u.regs.get? .x10 = some (stateAddress s))
    (key : u.regs.get? .x11 = some (base - 3068#64)) (keySize : u.regs.get? .x12 = some 2)
    (value : u.regs.get? .x13 = some (endpointAddress s + 16#64)) (valueSize : u.regs.get? .x14 = some 4)
    (ready : Discv5.EntrySet.RISCV64.Entry p u (entrySetPC base))
    (done : Discv5.EntrySet.RISCV64.Completed (entrySetPC base) u t trace) :
    ∀ e ∈ trace, EntryChildGranted p s base e :=
  entry_child_granted ready done (fun _ => child_text_inside)
    (fun _ => child_ipv4_read_inside entry sp state key keySize value valueSize)
    (fun _ => child_write_inside sp state)

theorem ipv6_entry_child_granted {p : Placement} {s u t : Machine} {base : Address}
    {trace : List Discv5.EntrySet.RISCV64.Access} (entry : Entry p s base)
    (sp : u.regs.get? .x2 = some (localStack s).base)
    (state : u.regs.get? .x10 = some (stateAddress s))
    (key : u.regs.get? .x11 = some (base - 3060#64)) (keySize : u.regs.get? .x12 = some 3)
    (value : u.regs.get? .x13 = some (endpointAddress s + 16#64)) (valueSize : u.regs.get? .x14 = some 16)
    (ready : Discv5.EntrySet.RISCV64.Entry p u (entrySetPC base))
    (done : Discv5.EntrySet.RISCV64.Completed (entrySetPC base) u t trace) :
    ∀ e ∈ trace, EntryChildGranted p s base e :=
  entry_child_granted ready done (fun _ => child_text_inside)
    (fun _ => child_ipv6_read_inside entry sp state key keySize value valueSize)
    (fun _ => child_write_inside sp state)

theorem udp_entry_child_granted {p : Placement} {s u t : Machine} {base : Address}
    {trace : List Discv5.EntrySet.RISCV64.Access} (entry : Entry p s base)
    (sp : u.regs.get? .x2 = some (localStack s).base)
    (state : u.regs.get? .x10 = some (stateAddress s))
    (key : u.regs.get? .x11 = some (base - 3064#64)) (keySize : u.regs.get? .x12 = some 3)
    (value : u.regs.get? .x13 = some ((localStack s).base + 112#64))
    (valueSize : u.regs.get? .x14 = some (portWidth p s))
    (ready : Discv5.EntrySet.RISCV64.Entry p u (entrySetPC base))
    (done : Discv5.EntrySet.RISCV64.Completed (entrySetPC base) u t trace) :
    ∀ e ∈ trace, EntryChildGranted p s base e :=
  entry_child_granted ready done (fun _ => child_text_inside)
    (fun _ => second_read_inside entry sp state key keySize value valueSize)
    (fun _ => child_write_inside sp state)

theorem udp6_entry_child_granted {p : Placement} {s u t : Machine} {base : Address}
    {trace : List Discv5.EntrySet.RISCV64.Access} (entry : Entry p s base)
    (sp : u.regs.get? .x2 = some (localStack s).base)
    (state : u.regs.get? .x10 = some (stateAddress s))
    (key : u.regs.get? .x11 = some (base - 3056#64)) (keySize : u.regs.get? .x12 = some 4)
    (value : u.regs.get? .x13 = some ((localStack s).base + 112#64))
    (valueSize : u.regs.get? .x14 = some (portWidth p s))
    (ready : Discv5.EntrySet.RISCV64.Entry p u (entrySetPC base))
    (done : Discv5.EntrySet.RISCV64.Completed (entrySetPC base) u t trace) :
    ∀ e ∈ trace, EntryChildGranted p s base e :=
  entry_child_granted ready done (fun _ => child_text_inside)
    (fun _ => second6_read_inside entry sp state key keySize value valueSize)
    (fun _ => child_write_inside sp state)

theorem store_child_granted {p : Placement} {s u t : Machine} {base : Address}
    {trace : List Discv5.StoreBE.RISCV64.Access} (entry : Entry p s base)
    (ready : Discv5.StoreBE.RISCV64.Entry (storePlacement p) (storeBEPC base) u)
    (done : Discv5.StoreBE.RISCV64.Call (storeBEPC base) u t trace)
    (outInside : ∀ a, (Discv5.StoreBE.RISCV64.output u).Contains a → (stack s).Contains a) :
    ∀ e ∈ trace, StoreChildGranted p s base e := by
  have safety := _root_.RISCV64.discv5_store_be.equal.memorySafety (storePlacement p) (storeBEPC base) u t trace ready done
  intro e member
  refine ⟨?_,?_⟩
  · intro g hg i hi
    have inside := (safety.1 e member g hg).1 i hi
    have text := store_code_inside inside
    exact ⟨text,entry.platform.execGrant _ text⟩
  · intro a hw
    have inFilter : a ∈ trace.filterMap Discv5.StoreBE.RISCV64.Access.write := by
      apply List.mem_filterMap.mpr
      exact ⟨e,member,hw⟩
    have inside := (safety.2.1 a inFilter).1
    have writable : Writable s a := ⟨stack s,by simp [writeRegions],outInside a inside⟩
    exact ⟨writable,entry.platform.writeGrant a writable⟩

theorem endpoint_store_granted {p : Placement} {s u t : Machine} {base : Address}
    {trace : List Discv5.StoreBE.RISCV64.Access} (entry : Entry p s base)
    (pointer : u.regs.get? .x10 = some ((localStack s).base + 112#64))
    (length : u.regs.get? .x12 = some (portWidth p s))
    (ready : Discv5.StoreBE.RISCV64.Entry (storePlacement p) (storeBEPC base) u)
    (done : Discv5.StoreBE.RISCV64.Call (storeBEPC base) u t trace) :
    ∀ e ∈ trace, StoreChildGranted p s base e :=
  store_child_granted entry ready done (store_output_inside entry pointer length).2.2

end Discv5.SetEndpoint.RISCV64
