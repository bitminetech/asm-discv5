import Proofs.Discv5DeriveKeysHashFrame
import Proofs.Discv5DeriveKeysRISCV64HashCall

namespace Discv5.DeriveKeys.RISCV64

open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.HMACSHA256 (Routine)
open Crypto.HMACSHA256.RISCV64
open Crypto.HKDFSHA256.RISCV64 (extract extractCallee extractFrame ExtractCall extractStack)
open Crypto.RISCV64 (CPU Memory callerImage)

set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

variable {s u v : CPU} {layout : LinkLayout} {base : Address} {secret : ByteArray}

open Crypto.HKDFSHA256.RISCV64 (ExtractResult)
open Crypto.HMACSHA256 (regionSlice)
open Discv5.Imported.HKDFExtract (derive_keys_scratch_room packedOutput output_from_native)
open Crypto.ARM64.Imported (memoryBytes32)

theorem Layout.spillWindow (s : CPU) (h : Layout s) :
    Window (Discv5.DeriveKeys.RISCV64.stack s)
      ⟨frameSP s + BitVec.ofNat 64 0, 104 - 0⟩ 1392 (104 - 0) := by
  refine ⟨?_, h.valid, by change 1392 + (104 - 0) ≤ 2256; decide⟩
  unfold regionSlice Discv5.DeriveKeys.RISCV64.stack
  congr 1
  bv_omega

theorem ExtractSite.changed (site : ExtractSite layout s u secret)
    (h : Layout s) (size : secret.size = 33)
    (result : ExtractResult base u v (salt (inputs s)) (ikm secret) 136 (fun _ => True)) :
    let t := extractCallee base u
    ∀ p, ¬ (extractFrame u).Contains p → ¬ (entryWorkspace t).Contains p →
      ¬ (entryScratch t 136).Contains p → ¬ (entryMac t).Contains p →
      v.mem.cells p = u.mem.cells p := by
  intro t p frame locals scratch mac
  have e := site.hmac h base
  have inner : Region.mk (u.reg 12#5 + 8#64) (88 + (ikm secret).bytes.size) =
      regionSlice (entryScratch t 136) 8 121 := by
    change Region.mk (u.reg 12#5 + 8#64) (88 + secret.size) =
      regionSlice (entryScratch (extractCallee base u) 136) 8 121
    rw [size, entryScratch, show u.reg 12#5 = workspace s + 152#64 from site.scratchPtr,
      show (extractCallee base u).reg 12#5 = workspace s + 152#64 from e.scratchPtr]
    rfl
  have dest : entryMac u = entryMac t := by
    unfold t entryMac
    rw [show u.reg 13#5 = workspace s + 312#64 from site.prkPtr,
      show (extractCallee base u).reg 13#5 = workspace s + 312#64 from e.prkPtr]
  have eq := result.frame (derive_keys_scratch_room _ size) p trivial frame locals
  rw [inner, dest] at eq
  have value := eq (fun hit => scratch (Crypto.HMACSHA256.regionSlice_inside _
    8 121 (e.scratchWindow h).valid (by change 8 + 121 ≤ 136; decide) p hit)) mac
  exact value

theorem ExtractSite.kept (site : ExtractSite layout s u secret)
    (h : Layout s) (size : secret.size = 33)
    (result : ExtractResult base u v (salt (inputs s)) (ikm secret) 136 (fun _ => True)) :
    Saved s v.mem ∧ Header v.mem (workspace s + 288#64) 56 32 ∧
      ∀ p, ¬ (Discv5.DeriveKeys.RISCV64.stack s).Contains p → v.mem.cells p = s.mem.cells p := by
  have e := site.hmac h base
  have f := site.frameWindow h
  have t := e.stackWindow h
  have b := e.scratchWindow h
  have d := e.macWindow h
  have w := Layout.spillWindow s h
  have k : Window (Discv5.DeriveKeys.RISCV64.stack s) ⟨workspace s + 288#64, 24⟩ 1792 24 :=
    ⟨Layout.workSlice (s := s) 288 24, h.valid, by change 1792 + 24 ≤ 2256; decide⟩
  have same := site.changed h size result
  refine ⟨site.spills.keep (w.retain (lo := 0) (hi := 104) ?_),
    site.data.keyHeader.keep ?_, ?_⟩
  · intro p hit
    exact same p
      (fun other => w.apart f (by decide) p ⟨hit, other⟩)
      (fun other => w.apart t (by decide) p ⟨hit, other⟩)
      (fun other => w.apart b (by decide) p ⟨hit, other⟩)
      (fun other => w.apart d (by decide) p ⟨hit, other⟩)
  · intro j
    have hit := k.hit j j.isLt
    exact same _
      (fun other => k.apart f (by decide) _ ⟨hit, other⟩)
      (fun other => k.apart t (by decide) _ ⟨hit, other⟩)
      (fun other => k.apart b (by decide) _ ⟨hit, other⟩)
      (fun other => k.apart d (by decide) _ ⟨hit, other⟩)
  · intro p away
    exact (same p (fun hit => away (f.inside p hit)) (fun hit => away (t.inside p hit))
      (fun hit => away (b.inside p hit)) (fun hit => away (d.inside p hit))).trans
        (site.outside p away)

theorem ExtractSite.derived (site : ExtractSite layout s u secret) (size : secret.size = 33)
    (result : ExtractResult base u v (salt (inputs s)) (ikm secret) 136 (fun _ => True)) :
    v.reg 10#5 = 0#64 ∧
      packedOutput (memoryBytes32 v.mem (workspace s + 312#64)) = prk (inputs s) secret := by
  have answer := (output_from_native _ _ 136 _ _ result.status result.mac).success
    (derive_keys_scratch_room _ size)
  rw [show u.reg 13#5 = workspace s + 312#64 from site.prkPtr] at answer
  exact answer

end Discv5.DeriveKeys.RISCV64
