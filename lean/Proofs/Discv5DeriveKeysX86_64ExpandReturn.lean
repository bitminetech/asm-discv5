import Proofs.Discv5DeriveKeysX86_64ExpandEntry

namespace Discv5.DeriveKeys.X86_64

open Crypto.Baseline (Region Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.HMACSHA256 (Routine)
open Crypto.HMACSHA256.X86_64
open Crypto.HKDFSHA256 (ExpandBuffers)
open Crypto.HKDFSHA256.X86_64 (expandBuffers expand ExpandCall ExpandInvocation returnSlot expandImage)
open Crypto.HKDFSHA256.X86_64 renaming expandCode → expandText
open Crypto.HMACSHA256 (regionSlice stackRegion)
open X86
open Crypto.X86_64 (byteView imageRegion ImageLoaded byteView_read64)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC)

set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

variable {s u v : Cpu} {layout : LinkLayout} {base : Address} {secret : ByteArray} {a : Authority}

open Crypto.HKDFSHA256.X86_64 (ExpandResult expandScratchWritten expandOutputWritten)
open Crypto.HMACSHA256 (regionSlice_inside)
open AES128GHASH.RV64 (octets)

theorem ExpandSite.derived (site : ExpandSite layout s u secret)
    (result : ExpandResult (expansion u) u v (keyList (inputs s) secret) (context (inputs s)) 32
      (fun _ => True)) :
    v.regs.get .rax = 0 ∧
    octets (byteView v.mem) (workspace s + 720#64) 32 = (material (inputs s) secret).data.toList := by
  have post := Discv5.Imported.HKDFExpand.result_from_native (byteView v.mem) (expansion u)
    (keyList (inputs s) secret) (context (inputs s)) 32 _ result.status result.success
  rw [site.placement] at post
  exact expand_payload post

theorem ExpandSite.changed (site : ExpandSite layout s u secret) (h : Layout s)
    (result : ExpandResult (expansion u) u v (keyList (inputs s) secret) (context (inputs s)) 32
      (fun _ => True)) (p : Address)
    (clear : ¬ (expansion u).stack.Contains p)
    (scratch : ¬ (expansion u).scratch.Contains p)
    (output : ¬ (expansion u).output.Contains p) :
    (byteView v.mem).cells p = (byteView u.mem).cells p := by
  have w := site.areas h
  have fit : 8 + (121 + (context (inputs s)).bytes.size) ≤ (expansion u).scratch.bytes := by
    change 8 + (121 + (info (inputs s).initiator (inputs s).recipient).size) ≤ 224
    rw [info_size]; decide
  have value := result.frame p trivial clear
    (fun hit => scratch (regionSlice_inside _ 8 _ w.scratch.valid fit p hit))
    (fun hit => output (regionSlice_inside _ 8 (16 + 32) w.output.valid
      (by change 8 + (16 + 32) ≤ 56; decide) p hit))
  simp [byteView, Arm64.Memory.ofFn, value]

theorem ExpandSite.kept (site : ExpandSite layout s u secret) (h : Layout s)
    (result : ExpandResult (expansion u) u v (keyList (inputs s) secret) (context (inputs s)) 32
      (fun _ => True)) :
    Saved s v.mem ∧ ∀ p, ¬ (Discv5.DeriveKeys.X86_64.stack s).Contains p →
      (byteView v.mem).cells p = (byteView s.mem).cells p := by
  have w := site.areas h
  have spills := Layout.spillWindow s h
  have same := site.changed h result
  refine ⟨site.spills.keep (spills.retain (lo := 760) (hi := 816) ?_), ?_⟩
  · intro p hit
    exact same p
      (fun other => spills.apart w.stack (by decide) p ⟨hit, other⟩)
      (fun other => spills.apart w.scratch (by decide) p ⟨hit, other⟩)
      (fun other => spills.apart w.output (by decide) p ⟨hit, other⟩)
  · intro p away
    exact (same p (fun hit => away (w.stack.inside p hit))
      (fun hit => away (w.scratch.inside p hit))
      (fun hit => away (w.output.inside p hit))).trans (site.outside p away)

end Discv5.DeriveKeys.X86_64
