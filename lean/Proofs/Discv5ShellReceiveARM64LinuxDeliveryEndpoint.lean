import Proofs.Discv5ShellReceiveARM64LinuxDeliveryBase

namespace Discv5.ShellReceive.ARM64.Linux

open Arm64 Discv5.Baseline
open Discv5.ShellEndpoint.ARM64 (readEndpoint)

private theorem endpoint_payload_outside (s : State) (n : Nat) (fit : n < packetCapacity) :
    ¬ Discv5.ShellSockaddr.ARM64.Within ((eventStorage s).base + 16#64) 32 (padAddress s (56+n)) := by
  rintro ⟨i, inside, location⟩
  unfold padAddress at location
  rw [BitVec.add_assoc, ← show BitVec.ofNat 64 16 = 16#64 from rfl,
    ← BitVec.ofNat_add, BitVec.add_right_inj] at location
  have nums := congrArg BitVec.toNat location
  unfold packetCapacity at fit
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 56+n < 2^64),
    Nat.mod_eq_of_lt (by omega : 16+i < 2^64)] at nums
  omega

theorem endpoint_delivery {table socket deadline s t} (e : Entry table socket deadline s)
    (start : Cursor s t 56) (dg : Datagram)
    (size : (t.readReg64 .x0).toNat = (dg.bytes.take packetCapacity).length)
    (input : Discv5.ShellEndpoint.reference (Discv5.ShellEndpoint.ARM64.fields .linux (atEndpoint s t)) =
      Discv5.ShellEndpoint.reference dg.sender)
    (payload : ∀ i : Fin (dg.bytes.take packetCapacity).length,
      t.mem.read8 (padAddress s (56 + i.val)) = (dg.bytes.take packetCapacity)[i].toBitVec) :
    ∃ trace u, Replay s t trace [] u ∧ trace.length ≤ 77 ∧
      Frame s u ∧ ReturnedABI s u ∧
      EventImage s u (received .linux ⟨socket, packetCapacity, senderCapacity⟩ (.transferred dg)) := by
  obtain ⟨front, child, decode, l₁, at60, sizeReg, spec, frame⟩ := recv_to_endpoint e start
  obtain ⟨mid, dispatch, l₂, route⟩ := dispatch_endpoint e at60
  let next := afterEndpointRoute s child
  have toAddr : (atEndpoint s t).readReg64 .x1 = (eventStorage s).base + 16#64 :=
    congrArg (fun a : Address => a + 16#64) start.eventAddr
  have ret := spec.1.trans (congrArg Prod.fst input)
  have decoded := spec.2.trans (congrArg Prod.snd input)
  have resolved : readEndpoint next.mem ((eventStorage s).base + 16#64) =
      (Discv5.ShellEndpoint.reference dg.sender).2 := by
    change readEndpoint child.mem ((eventStorage s).base + 16#64) = _
    change readEndpoint child.mem ((atEndpoint s t).readReg64 .x1) = _ at decoded
    rwa [toAddr] at decoded
  by_cases unsupported : (Discv5.ShellEndpoint.reference dg.sender).1 = 0
  · have zero := ret.trans unsupported
    have slot : endpointRoute child = 76 := if_pos zero
    rw [slot] at route
    obtain ⟨back, returned, l₃, safe, abi⟩ :=
      idle_return e route.frame route.saved route.running route.stack route.eventAddr route.position
    have image := idle_image route.eventAddr (unsupportedFamily .linux) rfl
    refine ⟨_, _, (decode.append dispatch).append returned, ?_, safe, abi, ?_⟩
    · simp only [List.length_append, l₂, l₃]
      omega
    · simpa only [received, if_pos unsupported] using image
  · have nonzero : child.readReg64 .x0 ≠ 0 := fun bad => unsupported (ret.symm.trans bad)
    have slot : endpointRoute child = 62 := if_neg nonzero
    rw [slot] at route
    have bytes := List.length_take_le packetCapacity dg.bytes
    have count : (next.readReg64 (.gpr 22)).toNat = (dg.bytes.take packetCapacity).length :=
      (congrArg BitVec.toNat sizeReg).trans size
    have small : (next.readReg64 (.gpr 22)).toNat ≤ 1280 := by rw [count]; exact bytes
    obtain ⟨back, u, returned, l₃, safe, abi, mem⟩ :=
      datagram_return e route.frame route.saved route.running route.stack route.eventAddr route.position small
    have data (i : Fin (dg.bytes.take packetCapacity).length) :
        next.mem.read8 (padAddress s (56 + i.val)) = (dg.bytes.take packetCapacity)[i].toBitVec := by
      have past := endpoint_payload_outside s i.val (Nat.lt_of_lt_of_le i.isLt bytes)
      have granted : ¬ Discv5.ShellSockaddr.ARM64.Within (Discv5.ShellEndpoint.ARM64.output (atEndpoint s t)) 32
          (padAddress s (56 + i.val)) := by
        change ¬ Discv5.ShellSockaddr.ARM64.Within ((atEndpoint s t).readReg64 .x1) 32 _
        rw [toAddr]
        exact past
      have same := frame.1 _ granted
      change child.mem.read8 (padAddress s (56 + i.val)) = _
      unfold Memory.read8
      rw [same]
      exact payload i
    rw [count] at mem
    have event := datagram_image e route.eventAddr _ _ count bytes resolved data mem
    refine ⟨_, u, (decode.append dispatch).append returned, ?_, safe, abi, ?_⟩
    · simp only [List.length_append, l₂]
      omega
    · simpa only [received, if_neg unsupported] using event

end Discv5.ShellReceive.ARM64.Linux
