import Proofs.Discv5ShellOpenRISCV64LinuxNameBytes
import Proofs.Discv5ShellOpenRISCV64LinuxEndpointPeer

namespace Discv5.ShellOpen.RISCV64.Linux

open Discv5.ShellOpen.Linux
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellReceive.RISCV64.Linux (Placement memoryView inRegions readGPR accesses operands
  RAM complete storePartial endpointPlacement EndpointObservation executeScalar prepare retire GPR Registers update agrees)
open Discv5.ShellReceive.RISCV64.Linux (Local StoreWidth ordinaryInstruction ArithmeticReady
  agreesNext agreesPC agreesWrite)

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine Site granulesAt)
open Discv5.ShellNow.LinuxRISCV64 (pc sp link)
open Discv5.ENREndpoint.RISCV64 (writeRAM)

variable {ep : UDPEndpoint} {c : Exchange} {place : Placement} {s : Machine}
  {rf : Registers} {state after : RunState} {slot : Slot} {v : Surface}
  {log : List Receipt} {bound : Nat}


open Discv5.ENREndpoint (Endpoint)
open Discv5.ShellEndpoint.LinuxRISCV64 (Owned readEndpoint)

def withEndpoint (ep : UDPEndpoint) (value : Endpoint) : Surface
  | .port => value.port
  | .family => value.family
  | .low => value.low
  | .high => value.high
  | i => initialized ep i

variable {t u : Machine}

theorem tailAfterEndpoint (e : Entry place ep s) (tail : Tail place s t)
    (memory : ∀ a, ¬Owned (endpointPlacement place t) (endpointPointer s) a →
      u.mem[a.toNat]? = t.mem[a.toNat]?) : Tail place s u := by
  intro i lo hi
  apply Eq.trans _ (tail i lo hi)
  apply memory
  rintro ⟨v, inside, alias⟩
  have cell := offset_in_region (e.valid (context s) (by simp [writableRegions])) hi
  have ne : v ≠ (context s).base + BitVec.ofNat 64 i :=
    fun eq => e.contextApart _ cell (eq ▸ endpointInside e inside)
  exact e.scratchAliases _ _ (endpointWrite e inside) ⟨context s, by simp [writableRegions], cell⟩ ne alias

theorem beforeEndpoint (e : Entry place ep s) (i : Cell) (early : i.offset < 24)
    {j : Nat} (hj : j < 8) :
    ¬(Discv5.ShellEndpoint.LinuxRISCV64.output (endpointPointer s)).Contains
        (i.addr s + BitVec.ofNat 64 j) := by
  intro inside
  by_cases ctx : i.inContext
  · have here := i.within e hj
    rw [Cell.region, if_pos ctx] at here
    exact e.contextApart _ here (endpointInside e inside)
  · have endOff : i.offset + 8 ≤ 24 := by cases i <;> first | exact of_decide_eq_true rfl | contradiction
    have lower := inside.1
    rw [Cell.addr, Cell.region, if_neg ctx, BitVec.add_assoc, ← BitVec.ofNat_add] at lower
    change ((eventStorage s).base + 24#64).toNat ≤
      ((eventStorage s).base + BitVec.ofNat 64 (i.offset + j)).toNat at lower
    have valid : (eventStorage s).base.toNat + 56 ≤ 2^64 :=
      e.valid (eventStorage s) (by simp [writableRegions])
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at lower
    change ((eventStorage s).base.toNat + 24) % 2^64 ≤ _ at lower
    rw [Nat.mod_eq_of_lt (by omega : (eventStorage s).base.toNat + 24 < 2^64)] at lower
    have := Nat.mod_le ((eventStorage s).base.toNat + (i.offset + j) % 2^64) (2^64)
    have := Nat.mod_le (i.offset + j) (2^64)
    omega

theorem endpointOutput (e : Entry place ep s) (orig : inspect place s t = initialized ep)
    (memory : ∀ a, ¬Owned (endpointPlacement place t) (endpointPointer s) a →
      u.mem[a.toNat]? = t.mem[a.toNat]?) {value : Endpoint}
    (payload : readEndpoint (endpointPlacement place t) u (endpointPointer s) = value) :
    inspect place s u = withEndpoint ep value := by
  have same (i : Cell) (h : i.offset < 24) : inspect place s u i = initialized ep i := by
    apply (show WordAt place t (i.addr s) _ from congrFun orig i).transfer
    intro j hj
    apply memory
    rintro ⟨v, inside, alias⟩
    have ne : v ≠ i.addr s + BitVec.ofNat 64 j := fun eq => beforeEndpoint e i h hj (eq ▸ inside)
    exact e.scratchAliases _ _ (endpointWrite e inside) ⟨_, i.writable s, i.within e hj⟩ ne alias
  funext i
  cases i
  · exact same .fd (by decide)
  · exact same .tag (by decide)
  · exact same .size (by decide)
  · exact same .kind (by decide)
  · exact same .error (by decide)
  · exact congrArg Endpoint.port payload
  · have part := congrArg Endpoint.family payload
    change mappedBytes _ ((eventStorage s).base + 24#64 + 8#64) 8 = _ at part
    rw [BitVec.add_assoc] at part
    exact part
  · have part := congrArg Endpoint.low payload
    change mappedBytes _ ((eventStorage s).base + 24#64 + 16#64) 8 = _ at part
    rw [BitVec.add_assoc] at part
    exact part
  · have part := congrArg Endpoint.high payload
    change mappedBytes _ ((eventStorage s).base + 24#64 + 24#64) 8 = _ at part
    rw [BitVec.add_assoc] at part
    exact part


end Discv5.ShellOpen.RISCV64.Linux
