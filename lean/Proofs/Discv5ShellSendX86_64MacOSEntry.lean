import Models.Discv5ShellSendX86_64MacOSTrace
import Models.Discv5ShellSendX86_64MacOSEntry
import Proofs.Discv5ShellSendX86_64MacOSReplay
import Proofs.Discv5ShellSendX86_64MacOSCalls
import Proofs.Discv5ShellSockaddrX86_64Fetch
import Proofs.Discv5ENREndpointX86_64Memory

namespace Discv5.ShellSend.X86_64.MacOS

open X86 Discv5.Baseline
open Discv5.ShellSend.X86_64.Linux (frame eventRegion)
open Discv5.ENREndpoint.X86_64 (region_offset)
open Discv5.Bucket.X86_64 (read_word_unchanged)

set_option maxRecDepth 4000


def Site.blockBase (base : Val) : Site → Val
  | .wrapper _ => base

def Site.blockImage : Site → List UInt8
  | .wrapper _ => wrapperImage

def Site.blockOffset : Site → Nat
  | .wrapper i => eagerOffsets[i.val]!

def Site.region (base : Val) (site : Site) : Region :=
  ⟨site.blockBase base, site.blockImage.length⟩

theorem Site.ripBlock (base : Val) (site : Site) :
    site.address base = site.blockBase base + BitVec.ofNat 64 site.blockOffset := by
  cases site with
  | wrapper => rfl

theorem wrapper_bytes_fits (i : WrapperSite) :
    eagerOffsets[i.val]! + eagerWidth i ≤ wrapperImage.length ∧ 0 < eagerWidth i := by
  revert i
  decide +kernel

theorem Site.fits (site : Site) : site.blockOffset + site.bytes.length ≤ site.blockImage.length := by
  cases site with
  | wrapper i =>
    simpa only [Site.blockOffset, Site.bytes, Site.blockImage, siteBytes, List.length_take, List.length_drop, Nat.min_eq_left
      (show eagerWidth i ≤ wrapperImage.length - eagerOffsets[i.val]! by
        have := (wrapper_bytes_fits i).1
        omega)] using (wrapper_bytes_fits i).1

theorem Site.positive (site : Site) : 0 < site.bytes.length := by
  cases site with
  | wrapper i =>
    simp only [Site.bytes, siteBytes, List.length_take, List.length_drop, Nat.min_eq_left
      (show eagerWidth i ≤ wrapperImage.length - eagerOffsets[i.val]! by
        have := (wrapper_bytes_fits i).1
        omega), (wrapper_bytes_fits i).2]

theorem Site.bytes_get (site : Site) (i : Nat) (fit : i < site.bytes.length) :
    site.bytes[i] = site.blockImage[site.blockOffset + i]'(by have := site.fits; omega) := by
  cases site with
  | wrapper idx => simp [Site.bytes, Site.blockImage, Site.blockOffset, siteBytes]

theorem Site.codeMem (base : Val) (site : Site) : site.region base ∈ textRegions base := by
  cases site with
  | wrapper => simp [Site.region, Site.blockImage, Site.blockBase, textRegions, wrapperCode]

theorem ScopedEntry.site_loaded {api g table socket act s} (entry : ScopedEntry api g table socket act s)
    (site : Site) : loadedAt s.mem (site.blockBase s.rip) site.blockImage := by
  cases site with
  | wrapper => exact entry.wrapperLoaded

theorem ScopedEntry.stable {api g table socket act s} (entry : ScopedEntry api g table socket act s)
    (r : Region) (member : r ∈ textRegions s.rip ++ inputRegions s act) (a : Val)
    (inside : r.Contains a) : ¬mayWrite api s a := by
  rintro (stack | event | errno | legacy)
  · exact entry.writesSeparate _ (by simp [writableRegions]) _ member _ stack inside
  · exact entry.writesSeparate _ (by simp [writableRegions]) _ member _ event inside
  · exact entry.writesSeparate _ (by simp [writableRegions]) _ member _ errno inside
  · exact entry.writesSeparate _ (by simp [writableRegions]) _ member _ legacy inside

theorem ScopedEntry.site_byte {api g table socket act s} (entry : ScopedEntry api g table socket act s)
    (site : Site) (i : Nat) (fit : i < site.bytes.length) :
    (site.region s.rip).Contains (site.address s.rip + BitVec.ofNat 64 i) := by
  rw [site.ripBlock, BitVec.add_assoc, ← BitVec.ofNat_add]
  apply region_offset _ (entry.textValid _ (site.codeMem s.rip))
  change site.blockOffset + i < site.blockImage.length
  have := site.fits
  omega

theorem ScopedEntry.fetch_exact {api g table socket act s t} (entry : ScopedEntry api g table socket act s)
    (frame : Frame api s t) (site : Site) (pc : t.rip = site.address s.rip) :
    fetch t site = site.bytes := by
  apply List.ext_getElem
  · simp [fetch]
  · intro i _ fit
    simp only [fetch, List.getElem_map, List.getElem_range, pc]
    rw [frame _ (entry.stable _ (List.mem_append_left _ (site.codeMem s.rip)) _
      (entry.site_byte site i fit)), site.ripBlock, BitVec.add_assoc, ← BitVec.ofNat_add]
    have within : site.blockOffset + i < site.blockImage.length := by
      have := site.fits
      omega
    rw [entry.site_loaded site _ within, getElem!_pos site.blockImage (site.blockOffset + i) within, site.bytes_get]

theorem ScopedEntry.userStep {api g table socket act s t u} (entry : ScopedEntry api g table socket act s)
    (frame : Frame api s t) (site : Site) (pc : t.rip = site.address s.rip)
    (live : t.ms = none) (exec : step site.instruction t = u) (p : Phase) :
    Edge api g table socket s.rip (continuation s) p t [.ordinary (observe t site.instruction)] [] p u := by
  have away : t.rip ≠ continuation s := by
    intro same
    have emp := (entry.outsideReturns (continuation s) (by simp)).2.2 _ (site.codeMem s.rip)
    apply emp
    rw [← same, pc]
    have inside := entry.site_byte site 0 site.positive
    change (site.region s.rip).Contains (site.address s.rip + 0#64) at inside
    simpa only [BitVec.add_zero] using inside
  exact .instruction site live away pc (entry.fetch_exact frame site pc) exec

theorem ScopedEntry.slot_value {api g table socket act s t} (entry : ScopedEntry api g table socket act s)
    (frame : Frame api s t) (name : Import) :
    t.mem.readSize .q (slotPC s.rip name) = (match name with
      | .sendto => api.sendto
      | .errno => api.errno) := by
  have slot : importSlot s.rip name ∈ inputRegions s act := by cases name <;> simp [inputRegions]
  have valid := entry.dataValid _ (List.mem_append_left _ slot)
  have same : t.mem.readSize .q (slotPC s.rip name) = s.mem.readSize .q (slotPC s.rip name) := by
    apply read_word_unchanged
    intro i bound
    exact frame _ (entry.stable _ (List.mem_append_right _ slot) _ (region_offset _ valid i bound))
  rw [same]
  cases name with
  | sendto => exact entry.sendSlot
  | errno => exact entry.errnoSlot


def APIs.address (api : APIs) : Import → Val
  | .sendto => api.sendto
  | .errno => api.errno

def importSite : Import → WrapperSite
  | .sendto => ⟨29, by change 29 < 44; omega⟩
  | .errno => ⟨32, by change 32 < 44; omega⟩

theorem ScopedEntry.reachesBoundImport {api g table socket act initial caller}
    (entry : ScopedEntry api g table socket act initial) (name : Import) (live : caller.ms = none)
    (stable : Frame api initial caller) (pc : caller.rip = initial.rip + callOffset name)
    (callSlotWithin : ∀ i < 8,
      (frame initial.regs.rsp).Contains (caller.regs.rsp - 8 + BitVec.ofNat 64 i))
    (p : Phase) (sp : caller.regs.rsp = initial.regs.rsp - 184) :
    ∃ trace t, Replay api g table socket initial.rip (continuation initial) p caller trace [] p t ∧
      trace.length = 1 ∧ t.rip = api.address name ∧ t.ms = none ∧
      arguments t = arguments caller ∧ Frame api initial t ∧ t.regs.rsp = caller.regs.rsp - 8 ∧
      t.mem.readSize .q t.regs.rsp = returnPC initial.rip name ∧
      t.mem = caller.mem.writeN (caller.regs.rsp - 8) (returnPC initial.rip name) 8 ∧
      t.regs.r12 = caller.regs.r12 ∧ trace = [importObservation initial name] := by
  have callOpcode : (Site.wrapper (importSite name)).instruction = importCall name := by
    cases name <;> rfl
  have callPC : caller.rip = (Site.wrapper (importSite name)).address initial.rip := by
    rw [pc]
    cases name <;> rfl
  have target := entry.slot_value stable name
  have native : canonical (api.address name) = true :=
    (entry.outsideReturns _ (by cases name <;> simp [APIs.address])).1
  let u := (caller.push .q (returnPC initial.rip name)).setRip (api.address name)
  have exec : step (Site.wrapper (importSite name)).instruction caller = u := by
    rw [callOpcode]
    exact import_call_step _ _ _ _ live pc target native
  have callRun := entry.userStep stable (.wrapper (importSite name)) callPC live exec p
  have uStable : Frame api initial u := by
    intro a outside
    change (caller.mem.writeN (caller.regs.rsp - 8) (returnPC initial.rip name) 8).read a = _
    rw [Discv5.Bucket.X86_64.writeN_outside, stable a outside]
    intro i fits equal
    exact outside (.inl (equal ▸ callSlotWithin i fits))
  refine ⟨_, u, .extend callRun (.empty _ _), rfl, rfl, live, rfl, uStable, rfl, ?_, rfl, rfl, ?_⟩
  · exact Discv5.Bucket.X86_64.read_write_word _ _ _
  · have slot : caller.regs.rsp - 8#64 = initial.regs.rsp - 192#64 := by
      rw [sp, BitVec.sub_sub]
      rfl
    change [Observation.ordinary (observe caller (Site.wrapper (importSite name)).instruction)] = _
    rw [callOpcode]
    have address : caller.rip + 6#64 + callDisp name = slotPC initial.rip name := by
      rw [pc]
      rfl
    change [Observation.ordinary ⟨caller.rip, 6, some (caller.rip + 6#64 + callDisp name, 8),
      some (caller.regs.rsp - 8#64, 8)⟩] = _
    rw [address, slot, pc]
    rfl

end Discv5.ShellSend.X86_64.MacOS
