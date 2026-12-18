import Proofs.Discv5ShellOpenRISCV64LinuxTrapPeer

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

open Discv5.ShellReceive.RISCV64.Linux (Outside)

variable {ep : UDPEndpoint} {c : Exchange} {place : Placement} {s : Machine}
  {rf : Registers} {state after : RunState} {slot : Slot} {v : Surface}
  {log : List Receipt} {bound : Nat}

def Workspace (s : Machine) (a : Address) : Prop :=
  ∃ i : Nat, 64 ≤ i ∧ i < 200 ∧ a = localBase s + BitVec.ofNat 64 i

theorem Workspace.inside (entry : Entry place ep s) {a : Address} (work : Workspace s a) :
    (frame s).Contains a := by
  obtain ⟨i, _, hi, rfl⟩ := work
  exact offset_in_region (entry.valid (frame s) (by simp [writableRegions])) (show i < 208 by omega)

theorem Workspace.writable (entry : Entry place ep s) {a : Address} (work : Workspace s a) :
    inRegions (writableRegions s) a := ⟨_, by simp [writableRegions], work.inside entry⟩

theorem Workspace.offset {offset width : Nat} (start : 64 ≤ offset) (endAt : offset + width ≤ 200)
    (i : Nat) (fit : i < width) : Workspace s
      (localBase s + BitVec.ofNat 64 offset + BitVec.ofNat 64 i) := by
  exact ⟨offset + i, by omega, by omega, by rw [BitVec.add_assoc, BitVec.ofNat_add]⟩

theorem Workspace.unchanged (entry : Entry place ep s) {t u : Machine}
    (writes : Outside place (Workspace s) t.mem u.mem)
    {a : Address} (writable : inRegions (writableRegions s) a) (outside : ¬Workspace s a) :
    u.mem[(place.backing a).toNat]? = t.mem[(place.backing a).toNat]? :=
  writes _ (fun b hit => entry.scratchAliases b a (hit.writable entry) writable
    (by intro eq; exact outside (eq ▸ hit)))

theorem saved_unchanged (entry : Entry place ep s) {t u : Machine}
    (saved : SavedFrame place s t rf) (writes : Outside place (Workspace s) t.mem u.mem) :
    SavedFrame place s u rf := by
  intro i
  apply (saved i).transfer
  intro j hj
  have lim := i.isLt
  apply Workspace.unchanged entry writes
  · exact ⟨frame s, by simp [writableRegions], region_span (entry.valid _ (by simp [writableRegions]))
      (offset := 8 * i.val) (width := 8) (by change 8 * i.val + 8 ≤ 208; omega) j hj⟩
  · rintro ⟨k, lo, hi, eq⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at eq
    have same := congrArg BitVec.toNat ((BitVec.add_right_inj _).mp eq)
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 8 * i.val + j < 2^64),
      Nat.mod_eq_of_lt (by omega : k < 2^64)] at same
    omega

theorem output_unchanged (entry : Entry place ep s) {t u : Machine}
    (view : inspect place s t = v) (writes : Outside place (Workspace s) t.mem u.mem) :
    inspect place s u = v := by
  funext i
  apply (show WordAt place t (i.addr s) (v i) from congrFun view i).transfer
  intro j hj
  exact Workspace.unchanged entry writes ⟨_, i.writable s, i.within entry hj⟩
    (fun inArea => i.off_stack entry _ (inArea.inside entry) (i.within entry hj))

theorem tail_unchanged (entry : Entry place ep s) {t u : Machine}
    (tail : Tail place s t) (writes : Outside place (Workspace s) t.mem u.mem) : Tail place s u := by
  intro i lo hi
  have here := offset_in_region (entry.valid (context s) (by simp [writableRegions])) hi
  exact (Workspace.unchanged entry writes ⟨context s, by simp [writableRegions], here⟩
    (fun inArea => entry.stackApart _ (inArea.inside entry) here)).trans (tail i lo hi)

theorem writesLimited (place : Placement) (s t : Machine) (c : Exchange) (op : Operation)
    (args : arguments place t op = request generic (scratch s) ep (allocated c.replies) op) :
    Outside place (Workspace s) t.mem (called place t c op).mem := by
  cases op <;> try exact Outside.refl _ _ _
  have vals := Call.name.inj args
  change Outside _ _ _ (applyWrites place t.mem (readGPR t (r 11)) (readGPR t (r 12)) c.writes)
  rw [vals.2.2.1, vals.2.2.2.1]
  exact (Outside.storePartial (Workspace.offset (s := s) (offset := 64) (width := 128)
    (by decide) (by decide)) t.mem c.writes.address).trans
    (Outside.storePartial (Workspace.offset (offset := 192) (width := 4)
      (by decide) (by decide)) _ c.writes.length)

end Discv5.ShellOpen.RISCV64.Linux
