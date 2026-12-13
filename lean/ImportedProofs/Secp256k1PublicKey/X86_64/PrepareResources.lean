import ImportedProofs.Secp256k1PublicKey.X86_64.EntryResources

namespace Discv5.Imported.Secp256k1PublicKey.X86_64

open X86
open Crypto.Baseline (Authority Region)
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.Kzg.FrMul.X86_64 (DataPermitted)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants data_grants_append saveWord save_word_accesses save_word_effect execute_append)
open Crypto.P256.ModPow.X86_64 (copy_control copy_grants empty_grant)

def localArea (s : Cpu) : Region := ⟨s.regs.get .rsp - 344#64, 296⟩
def xyRecord (base : Val) : Region := ⟨base + 0x2578#64, 64⟩
def zRecord (base : Val) : Region := ⟨base + 0x24d0#64, 32⟩

structure PreparationResources (base : Val) (s : Cpu) (a : Authority) : Prop where
  localValid : (localArea s).Valid
  localWrite : Writable a (localArea s)
  xyValid : (xyRecord base).Valid
  zValid : (zRecord base).Valid
  xyRead : Readable a (xyRecord base)
  zRead : Readable a (zRecord base)
  xyAway : (localArea s).Disjoint (xyRecord base)
  zAway : (localArea s).Disjoint (zRecord base)

private theorem store_grant {a : Authority} {s : Cpu} (src : GPR) (off : Val) (len : Nat)
    (write : DataPermitted a ⟨true, s.regs.get .rsp + off, 8⟩) :
    ∃ events, Crypto.Poly1305.X86_64.localAccesses s (saveWord .rsp off src len) = some events ∧
      ∀ x ∈ events, DataPermitted a x :=
  ⟨[_], save_word_accesses s .rsp off src len, fun _ hit => (List.mem_singleton.mp hit).symm ▸ write⟩

private theorem key_grants {a : Authority} {s : Cpu} (live : s.ms = none)
    (write : ∀ i, i + 8 ≤ 32 → DataPermitted a ⟨true, s.regs.get .rsp + BitVec.ofNat 64 i, 8⟩) :
    DataGrants a keyStores s := by
  simp only [keyStores, DataGrants]
  refine ⟨store_grant .r8 0 4 (write 0 (by decide)), ?_⟩
  rw [save_word_effect s .rsp 0 .r8 4 live]
  refine ⟨store_grant .r9 8 5 (write 8 (by decide)), ?_⟩
  rw [save_word_effect _ .rsp 8 .r9 5 (by exact live)]
  refine ⟨store_grant .r10 16 5 (write 16 (by decide)), ?_⟩
  rw [save_word_effect _ .rsp 16 .r10 5 (by exact live)]
  exact ⟨store_grant .r11 24 5 (write 24 (by decide)), trivial⟩

private theorem copy_separation {stack pool : Region} (valid : pool.Valid) (away : stack.Disjoint pool)
    (dst : Nat) (n : Nat) (fits : dst + n ≤ stack.bytes) (localValid : stack.Valid)
    (i : Nat) (hi : 8 * i + 8 ≤ pool.bytes) (j : Fin 8) :
    n ≤ (pool.base + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j.val -
      (stack.base + BitVec.ofNat 64 dst)).toNat := by
  let p := pool.base + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j.val
  have member : pool.Contains p := by
    change pool.Contains (_ + _ + _)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ valid _ (by have := j.isLt; omega)
  have sliced := Crypto.HMACSHA256.regionSlice_valid stack dst n localValid fits
  apply Crypto.ARM64.Imported.caller_outside_delta _ sliced
  intro hit
  exact away p ⟨Crypto.HMACSHA256.regionSlice_inside stack dst n localValid fits p hit, member⟩

private theorem xy_controls (u : Cpu) (live : u.ms = none) :
    xyStart u = {u with mem := keyed u, regs := u.regs.set .rdx (u.rip + 0x2507#64), rip := u.rip + 26#64} := by
  unfold xyStart
  rw [store_key u live, xyPointer, position _ _ (by exact live)]
  simp [BitVec.add_assoc]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 7000000 in
theorem PreparationResources.authorizes {base : Val} {s u : Cpu} {a : Authority}
    (h : PreparationResources base s a) (tested : Dispatched base s u) (valid : validScalar (scalarOf s)) :
    CopySeparation u ∧ DataGrants a scalarAndGenerator u := by
  have pc : u.rip = base + 0x71#64 := by
    unfold scalarOf at valid
    rw [tested.rip, if_pos valid]
  let x := xyStart u
  let z := zStart u
  have xe : x = _ := xy_controls u tested.live
  have xl : x.ms = none := by rw [xe]; exact tested.live
  have xStack : x.regs.get .rsp = (localArea s).base := by
    rw [xe, Regs.get_set_ne _ _ _ _ (by decide), tested.stack]
    rfl
  have xRead : x.regs.get .rdx = (xyRecord base).base := by
    rw [xe, Regs.get_set_same, pc]
    simp [xyRecord, BitVec.add_assoc]
  let beforeZ := execute xyCopy x
  have control := copy_control x .rdx .rsp 0 32 (fun i => if i = 0 then 3 else 4) (fun _ => 5) 8 xl (by decide)
  have ze : z = _ := position beforeZ 0x23cf control.live
  have zl : z.ms = none := (congrArg Cpu.ms ze).trans control.live
  have zStack : z.regs.get .rsp = (localArea s).base := by
    rw [ze, Regs.get_set_ne _ _ _ _ (by decide), show beforeZ.regs.get .rsp = _ from control.regs .rsp (by decide), xStack]
  have zRead : z.regs.get .rdx + 40#64 = (zRecord base).base := by
    rw [ze, Regs.get_set_same, show beforeZ.rip = _ from control.pc, show x.rip = _ from congrArg Cpu.rip xe, pc]
    change base + 0x71#64 + 26#64 + 71#64 + 7#64 + 0x23cf#64 + 40#64 = _
    simp [zRecord, BitVec.add_assoc]
  have w (i : Nat) (fit : i + 8 ≤ 296) :=
    blockWrite h.localValid h.localWrite i fit
  have xy := copy_grants (a := a) x .rdx .rsp 0 32 (fun i => if i = 0 then 3 else 4)
    (fun _ => 5) 8 xl (by decide) (by decide)
    ⟨fun i hi => by rw [xRead, Nat.zero_add]; exact blockRead h.xyValid h.xyRead (8 * i) (by change _ ≤ 64; omega),
      fun i hi => by rw [xStack]; exact w _ (by omega)⟩
  have zz := copy_grants (a := a) z .rdx .rsp 40 96 (fun _ => 4) (fun _ => 5) 4 zl (by decide) (by decide)
    ⟨fun i hi => by
        rw [BitVec.ofNat_add, ← BitVec.add_assoc, show BitVec.ofNat 64 40 = 40#64 from rfl, zRead]
        exact blockRead h.zValid h.zRead (8 * i) (by change _ ≤ 32; omega),
      fun i hi => by rw [zStack]; exact w _ (by omega)⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i hi j
    rw [show (xyStart u).regs.get .rdx = _ from xRead, show (xyStart u).regs.get .rsp = _ from xStack]
    exact copy_separation h.xyValid h.xyAway 32 64 (by change 96 ≤ 296; decide) h.localValid i
      (by change _ ≤ 64; omega) j
  · intro i hi j
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, show BitVec.ofNat 64 40 = 40#64 from rfl,
      show (zStart u).regs.get .rdx + 40#64 = _ from zRead, show (zStart u).regs.get .rsp = _ from zStack]
    exact copy_separation h.zValid h.zAway 96 32 (by change 128 ≤ 296; decide) h.localValid i
      (by change _ ≤ 32; omega) j
  · have keys := key_grants tested.live (fun i fit => by
      rw [tested.stack]; exact w i (by omega))
    simp only [prepare_code, data_grants_append, execute_append]
    exact ⟨⟨⟨⟨keys, empty_grant rfl, trivial⟩, xy⟩, ⟨empty_grant rfl, trivial⟩⟩, zz⟩

end Discv5.Imported.Secp256k1PublicKey.X86_64
