import ImportedProofs.Secp256k1Sign.DatagramEmptyRegionsRISCV64

namespace Discv5.OnDatagram.RISCV64.Example

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RISCV64.UserRAM (total ordinary machine Board Backed machine_board machine_byte)
open Discv5.Reseed.RISCV64 (VirtualState PeerPlatform TranslatedMemory)
open Crypto.AES128CTR.RISCV64 (CtrRoutine literals)
open Crypto.Baseline (Region)

set_option maxRecDepth 55000
set_option maxHeartbeats 5800000

open Discv5.PacketDecode.RISCV64 (scope inputBuffer nodeIdBuffer headerBuffer stackBuffer
  imageRegion protocolRegion ctrRegion constantRegion linkedAddress ctrAddress literalAddress
  fetchExtent protocolBytes Readable Writable WrapperLoaded DatagramLoader)
open Discv5.MessageDecrypt.RISCV64 (childView child_executable child_code_readonly child_scoped)
open Crypto.ARM64.Imported (allPerm_true_iff)
open Crypto.AES128CTR.RISCV64 (CtrCodeLoaded CtrLiteralsLoaded)

variable {s : CPU} {m : RegisterMachine}

open Discv5.MessageDecrypt.RISCV64 (child_perm childPermission)
open private child_lazy from ImportedProofs.Discv5MessageDecrypt.RISCV64.ChildPermission

theorem allowed (q : Addr) (h : loan.protected q) : ordinary q := by
  rcases h with h|h
  · have a := shared q h
    unfold executable at a
    unfold ordinary total
    omega
  · have b := exclusive q h
    unfold ordinary total
    omega

theorem stored (q : Addr) (h : loan.exclusive q) : writable q := by
  have b := exclusive q h
  exact ⟨allowed q (.inr h),by unfold executable;omega⟩

theorem readable (h : Running runtime m s) {r : Region}
    (v : r.Valid) (grant : ∀ p, r.Contains p → loan.protected p) :
    Readable (childView loan s).mem r := by
  refine ⟨v,?_⟩
  intro p hp
  have permit := grant p hp
  have lo : p.toNat < total := allowed _ permit
  have perm : cpu.mem.perm p = s.mem.perm p := h.permission p
  simp only [Arm64.Memory.canRead,Arm64.Memory.allPerm,Arm64.Memory.allNoLazyFree,
    child_lazy,child_perm,childPermission,if_pos permit,← perm]
  by_cases x : 0x40000 ≤ p.toNat ∧ p.toNat < 0x50000
  all_goals simp only [cpu,memory,Arm64.Memory.perm,if_pos lo,x,if_false];rfl

theorem writeable (h : Running runtime m s) {r : Region}
    (v : r.Valid) (grant : ∀ p, r.Contains p → loan.exclusive p) :
    Writable (childView loan s).mem r := by
  classical
  refine ⟨readable h v (fun q hq => .inr (grant q hq)),?_⟩
  intro p hp
  have w := grant p hp
  have permit : loan.protected p := .inr w
  have lo : p.toNat < total := allowed _ permit
  have no : ¬(0x40000 ≤ p.toNat ∧ p.toNat < 0x50000) := (stored p w).2
  have perm : cpu.mem.perm p = s.mem.perm p := h.permission p
  simp only [Arm64.Memory.canWrite,Arm64.Memory.allPerm,child_perm,childPermission,if_pos permit,
    ← perm,decide_eq_true w]
  simp only [cpu,memory,Arm64.Memory.perm,if_pos lo,if_neg no]
  rfl

theorem inside {r : Region} (valid : r.Valid) {i : Nat} (hi : i < r.bytes) :
    r.Contains (r.base + BitVec.ofNat 64 i) := by
  unfold Region.Valid at valid
  unfold Region.Contains
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  omega

theorem execute (h : Running runtime m s) {r : Region} (v : r.Valid)
    (grant : ∀ p, r.Contains p → PacketDecode.RISCV64.executable .node p) :
    (childView loan s).mem.canExec r.base r.bytes = true := by
  apply child_executable
  · apply (allPerm_true_iff _ (·.x) _ _).mpr
    intro j hj
    rw [← h.permission]
    exact text _ (decoder_text _ (grant _ (inside v hj)))
  · intro j hj
    exact .inl (.inr (.inr (.inr (.inr (grant _ (inside v hj))))))

theorem immutable (h : Running runtime m s) (q : Addr) (x : executable q) (p : loan.protected q) :
    let perm := (childView loan s).mem.perm q
    (perm.w && !perm.x) = false := by
  apply child_code_readonly q p
  rw [← h.permission]
  change ((cpu.mem.perm q).w && !(cpu.mem.perm q).x) = false
  simp [text q x]

end Discv5.OnDatagram.RISCV64.Example
