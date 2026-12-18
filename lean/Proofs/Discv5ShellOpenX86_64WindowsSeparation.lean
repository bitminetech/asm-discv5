import Proofs.Discv5ShellOpenX86_64WindowsFinish

namespace Discv5.ShellOpen.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellOpen.Windows

open Discv5.ShellReceive.X86_64.Linux (fetch)

set_option maxRecDepth 5000

def nativeOffset (i : Slot) : Val := BitVec.ofNat 64 offsets[i.val]!

theorem offsets_injective : ∀ i j : Slot, nativeOffset i = nativeOffset j → i = j := by
  decide +kernel

theorem pcAt_injective (base : Val) {i j : Slot} (eq : pcAt base i = pcAt base j) : i = j :=
  offsets_injective i j ((BitVec.add_right_inj base).mp eq)

private theorem slot_not_sockaddr : ∀ i : Slot, nativeOffset i ≠ (-(416 : Val)) := by decide +kernel
private theorem slot_not_endpoint : ∀ i : Slot, nativeOffset i ≠ (-(272 : Val)) := by decide +kernel

theorem ordinary_not_sockaddr {base : Val} {i : Slot} : pcAt base i ≠ sockaddrBase base := by
  intro eq
  rw [sockaddrBase, BitVec.sub_eq_add_neg] at eq
  exact slot_not_sockaddr i ((BitVec.add_right_inj base).mp eq)

theorem ordinary_not_endpoint {base : Val} {i : Slot} : pcAt base i ≠ endpointBase base := by
  intro eq
  rw [endpointBase, BitVec.sub_eq_add_neg] at eq
  exact slot_not_endpoint i ((BitVec.add_right_inj base).mp eq)

theorem sockaddr_not_endpoint {base : Val} : sockaddrBase base ≠ endpointBase base := by
  intro eq
  rw [sockaddrBase, endpointBase, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg] at eq
  exact (by decide : -(416 : Val) ≠ -(272 : Val)) ((BitVec.add_right_inj base).mp eq)

def relativeStub (op : Operation) := stub op 0

theorem stub_add (op : Operation) (base : Val) : stub op base = base + relativeStub op := by
  cases op <;> rfl

theorem stub_unique {op op' : Operation} {base : Val} (eq : stub op base = stub op' base) : op = op' := by
  rw [stub_add, stub_add op'] at eq
  have h := (BitVec.add_right_inj base).mp eq
  cases op <;> cases op' <;> first | rfl | contradiction

theorem ordinary_not_stub {base : Val} {i : Slot} {op : Operation} : pcAt base i ≠ stub op base := by
  have distinct : ∀ j : Slot, nativeOffset j ≠ relativeStub op := by cases op <;> decide +kernel
  rw [stub_add]
  exact fun eq => distinct i ((BitVec.add_right_inj base).mp eq)

theorem sockaddr_not_stub {base : Val} {op : Operation} : sockaddrBase base ≠ stub op base := by
  rw [stub_add, sockaddrBase, BitVec.sub_eq_add_neg]
  intro eq
  have h := (BitVec.add_right_inj base).mp eq
  cases op <;> contradiction

theorem endpoint_not_stub {base : Val} {op : Operation} : endpointBase base ≠ stub op base := by
  rw [stub_add, endpointBase, BitVec.sub_eq_add_neg]
  intro eq
  have h := (BitVec.add_right_inj base).mp eq
  cases op <;> contradiction

variable {g : Grants} {ep : UDPEndpoint} {s : Cpu} {op : Operation}

theorem ordinary_not_native (e : Entry g ep s) {i : Slot} : pcAt s.rip i ≠ api s op :=
  fun eq => (e.targets op).2.2.1 (.inl (eq ▸ inText e.codeValid i))

open Discv5.Bucket.X86_64 (offset_in)

theorem sockaddr_not_native (e : Entry g ep s) : sockaddrBase s.rip ≠ api s op := by
  intro eq
  apply (e.targets op).2.2.1
  rw [← eq]
  refine .inr (.inl ?_)
  simpa only [BitVec.add_zero] using offset_in e.sockaddrCodeValid
    (show 0 < (sockaddrText s.rip).size from by change 0 < Discv5.ShellSockaddr.X86_64.Profile.windows.image.length; decide +kernel)

theorem endpoint_not_native (e : Entry g ep s) : endpointBase s.rip ≠ api s op := by
  intro eq
  apply (e.targets op).2.2.1
  rw [← eq]
  refine .inr (.inr ?_)
  simpa only [BitVec.add_zero] using offset_in e.endpointCodeValid
    (show 0 < (endpointText s.rip).size from by change 0 < (Discv5.ShellEndpoint.X86_64.image .windows).length; decide +kernel)

theorem stub_not_native (e : Entry g ep s) {other : Operation} : stub other s.rip ≠ api s op :=
  fun eq => (e.targets op).2.2.2.2.2 other eq.symm


end Discv5.ShellOpen.X86_64.Windows
