import ImportedProofs.Secp256k1PublicKey.RISCV64.MemoryProgress

set_option maxRecDepth 12000

set_option maxHeartbeats 6000000

namespace Discv5.Imported.Secp256k1PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Baseline (Region)
open Crypto.P256.ModPow.RISCV64 (Readable Writable)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Kzg.FrFromDigest (digestWords)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid)
open Crypto.X25519.Invert.RISCV64 (execute)

structure GeneratorPool (base : Addr) (s : CPU) : Prop where
  xy : Readable s.mem (xyRecord base)
  z : Readable s.mem (zRecord base)
  xyAway : (fullStack s).Disjoint (xyRecord base)
  zAway : (fullStack s).Disjoint (zRecord base)
  xValue : (readLimbs s.mem (xyRecord base).base).value = generatorXM
  yValue : (readLimbs s.mem ((xyRecord base).base + 32#64)).value = generatorYM
  zValue : (readLimbs s.mem (zRecord base).base).value = generatorZM

theorem dispatch_progress {base : Addr} {s : CPU} (h : EntryGrants base s) :
    MemoryProgress s (dispatched s) := by
  have entry := h.rejection.entry
  have comp := entry.dispatch
  refine ⟨?_, ?_, ?_⟩
  · intro p away
    rw [comp.memory]
    exact saved_outside entry.savedValid p
      (fun hit => away (contains_sub h.stack (saved_slice s) (by decide : 1280 + 104 ≤ 1392) _ hit))
  · intro a ok
    exact execute_dispatch s ▸ allowed_after_run dispatchOps s a ok
  · intro p
    exact execute_dispatch s ▸ wrapper_permissions dispatchOps s p

theorem valid_dispatch_pc {base : Addr} {s : CPU} (h : EntryGrants base s)
    (valid : validScalar (digestWords s.mem (s.reg 10)).value) :
    (dispatched s).pc = base + 0x1ae#64 := by
  rw [h.rejection.entry.dispatch.pc, if_pos valid]

theorem table_addresses {base : Addr} {u : CPU} (pc : u.pc = base + 0x1ae#64) :
    generatorXY u = xyRecord base ∧ generatorZ u = zRecord base := by
  unfold generatorXY generatorZ xyRecord zRecord
  rw [pc]
  constructor <;> simp [BitVec.add_assoc]

theorem GeneratorPool.preparation {base : Addr} {s u : CPU} (h : GeneratorPool base s) (stk : StackResources s)
    (atStack : u.reg 2 = s.reg 2 - 400#64) (pc : u.pc = base + 0x1ae#64)
    (after : MemoryProgress s u) : PrepareInputs u := by
  obtain ⟨xAddr, zAddr⟩ := table_addresses pc
  have sub := contains_sub stk (preparation_slice atStack) (by decide : 992 + 128 ≤ 1392)
  have x := after.limbs h.xy.extent h.xyAway 0 (by change 32 ≤ 64; decide)
  have y := after.limbs h.xy.extent h.xyAway 32 (by change 64 ≤ 64; decide)
  have z := after.limbs h.z.extent h.zAway 0 (by change 32 ≤ 32; decide)
  simp only [BitVec.add_zero] at x z
  refine ⟨?_, xAddr.symm ▸ h.xy.extent, zAddr.symm ▸ h.z.extent, ?_, ?_, ?_, ?_, ?_⟩
  · rw [preparation_slice atStack]
    exact regionSlice_valid _ _ _ stk.valid (by decide : 992 + 128 ≤ 1392)
  · rw [xAddr]
    exact fun p hit => h.xyAway p ⟨sub p hit.1,hit.2⟩
  · rw [zAddr]
    exact fun p hit => h.zAway p ⟨sub p hit.1,hit.2⟩
  · rw [xAddr, x]; exact h.xValue
  · rw [xAddr, y]; exact h.yValue
  · rw [zAddr, z]; exact h.zValue

private theorem copyGroups_allowed {m : Crypto.RISCV64.Memory} (src dst : Addr) (rd wr n : Nat)
    (read : ∀ i < n, (Access.read (src + BitVec.ofNat 64 (rd + 8 * i)) .double).permitted m = true)
    (write : ∀ i < n, (Access.write (dst + BitVec.ofNat 64 (wr + 8 * i)) .double).permitted m = true) :
    ∀ grp ∈ copyGroups src dst rd wr n, ∀ a ∈ grp, a.permitted m = true := by
  induction n with
  | zero => intro g no; cases no
  | succ n ih =>
    intro g hit a atG
    rcases List.mem_append.mp hit with prior | pair
    · exact ih (fun i hi => read i (by omega)) (fun i hi => write i (by omega)) _ prior _ atG
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at pair
      rcases pair with rfl | rfl
      · rw [List.mem_singleton.mp atG]
        exact read n (by omega)
      · rw [List.mem_singleton.mp atG]
        exact write n (by omega)

set_option maxRecDepth 12000 in
theorem GeneratorPool.authorizes {base : Addr} {s u : CPU} (h : GeneratorPool base s) (stk : StackResources s)
    (sp : u.reg 2 = s.reg 2 - 400#64) (pc : u.pc = base + 0x1ae#64)
    (after : MemoryProgress s u) :
    ∀ grp ∈ prepareGroups u.pc (u.reg 2), ∀ a ∈ grp, a.permitted u.mem = true := by
  have wr := after.writable (stk.subWrite (by decide : 0 + 1392 ≤ 1392) (by decide : 0 % 8 = 0))
  have x := after.readable h.xy
  have z := after.readable h.z
  obtain ⟨xAddr,zAddr⟩ := table_addresses pc
  have store (off : Nat) (aligned : off % 8 = 0) (fit : off + 8 ≤ 400) :
      (Access.write (u.reg 2 + BitVec.ofNat 64 off) .double).permitted u.mem = true := by
    rw [sp, frame_window]
    have granted := wr.window (992 + off) (by omega) (by change _ ≤ 1392; omega)
    simpa [regionSlice] using granted
  have gx := copyGroups_allowed (m := u.mem) (u.pc + 0x2c4a#64) (u.reg 2) 0 32 8
    (fun i fit => by
      change (Access.read ((generatorXY u).base + BitVec.ofNat 64 (0 + 8 * i)) .double).permitted u.mem = true
      rw [xAddr]
      simpa only [Nat.zero_add] using x.window (8 * i) (by omega) (by change _ ≤ 64; omega))
    (fun i fit => store (32 + 8 * i) (by omega) (by omega))
  have gz := copyGroups_allowed (m := u.mem) (u.pc + 0x2b7a#64) (u.reg 2) 40 96 4
    (fun i fit => by
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]
      change (Access.read ((generatorZ u).base + BitVec.ofNat 64 (8 * i)) .double).permitted u.mem = true
      rw [zAddr]
      exact z.window (8 * i) (by omega) (by change _ ≤ 32; omega))
    (fun i fit => store (96 + 8 * i) (by omega) (by omega))
  intro grp groups a event
  unfold prepareGroups at groups
  rcases List.mem_append.mp groups with seen | zGroup
  · rcases List.mem_append.mp seen with earlier | none
    · rcases List.mem_append.mp earlier with first | xGroup
      · rcases List.mem_append.mp first with captured | none
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at captured
          rcases captured with rfl | rfl | rfl | rfl <;> rw [List.mem_singleton.mp event]
          · simpa only [BitVec.add_zero] using store 0 (by decide) (by decide)
          · exact store 8 (by decide) (by decide)
          · exact store 16 (by decide) (by decide)
          · exact store 24 (by decide) (by decide)
        · simp at none
          subst grp
          cases event
      · exact gx _ xGroup _ event
    · simp at none
      subst grp
      cases event
  · exact gz _ zGroup _ event

theorem prepared_progress {s u : CPU} (h : StackResources s)
    (sp : u.reg 2 = s.reg 2 - 400#64) (prior : MemoryProgress s u)
    (values : PreparedValues u (execute prepareOps u)) :
    MemoryProgress s (execute prepareOps u) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p away
    exact (values.frame p (fun hit => away (contains_sub h (preparation_slice sp)
      (by decide : 992 + 128 ≤ 1392) _ hit))).trans (prior.frame p away)
  · intro a ok
    have next := allowed_after_run (prepareOps.map Op.core) u a (prior.grants a ok)
    rwa [core_execution] at next
  · intro p
    have eq := wrapper_permissions (prepareOps.map Op.core) u p
    rw [core_execution] at eq
    exact eq.trans (prior.perms p)

end Discv5.Imported.Secp256k1PublicKey.RISCV64
