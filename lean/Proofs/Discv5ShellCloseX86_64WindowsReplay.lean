import Requirements.Discv5ShellCloseX86_64Windows
import Proofs.Discv5ShellCloseX86_64MacOSMemory

namespace Discv5.ShellClose.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.ShellClose.Windows (Context Request Completion)
open Discv5.ShellClose.X86_64.MacOS (Writes wordWrites)
open Discv5.ENREndpoint.X86_64 (region_offset)

set_option maxRecDepth 5500

def offsets : List Nat := (chunks.map List.length).scanl Nat.add 0

inductive Site where
  | wrapper (i : Fin chunks.length)
  | thunkClose
  | thunkCleanup

def Site.offset : Site → Val
  | .wrapper i => BitVec.ofNat 64 offsets[i.val]!
  | .thunkClose => 0xbb0
  | .thunkCleanup => 0xbf0

def Site.localOffset : Site → Nat
  | .wrapper i => offsets[i.val]!
  | _ => 0

def Site.section (s : Cpu) : Site → Region
  | .wrapper _ => ⟨s.rip, body.length⟩
  | .thunkClose => ⟨closePC s.rip, 6⟩
  | .thunkCleanup => ⟨cleanupPC s.rip, 6⟩

def Site.encoding : Site → List UInt8
  | .wrapper i => chunks[i.val]
  | .thunkClose => closeThunk
  | .thunkCleanup => cleanupThunk

def Site.instruction (site : Site) : Instr := (decode site.encoding).getD ⟨.nop none, 1⟩

def Site.pc (site : Site) (base : Val) : Val := base + site.offset

theorem Site.decoded (site : Site) :
    decode site.encoding = some site.instruction ∧ site.instruction.len = site.encoding.length := by
  cases site with
  | wrapper i => revert i; decide +kernel
  | thunkClose => decide +kernel
  | thunkCleanup => decide +kernel

theorem basedAddress (s : Cpu) (site : Site) :
    site.pc s.rip = (site.section s).base + BitVec.ofNat 64 site.localOffset := by
  cases site <;> simp [Site.pc, Site.offset, Site.section, Site.localOffset, closePC, cleanupPC]

private theorem bodyEncoding (i : Fin chunks.length) :
    (body.drop offsets[i.val]!).take chunks[i.val].length = chunks[i.val] ∧
      offsets[i.val]! + chunks[i.val].length ≤ body.length := by
  revert i
  decide +kernel

theorem siteSection (s : Cpu) (site : Site) :
    site.section s ∈ codeRegions s := by
  cases site <;> simp [codeRegions, Site.section]

theorem siteFits (s : Cpu) (site : Site) :
    site.localOffset + site.encoding.length ≤ (site.section s).size := by
  cases site with
  | wrapper i => exact (bodyEncoding i).2
  | thunkClose => change 0 + closeThunk.length ≤ 6; decide
  | thunkCleanup => change 0 + cleanupThunk.length ≤ 6; decide

private theorem positive (site : Site) : 0 < site.encoding.length := by
  cases site with
  | wrapper i => revert i; decide +kernel
  | thunkClose => decide
  | thunkCleanup => decide

private theorem translatedSites (base : Val) :
    sites base = (sites 0).map (fun pair => (base + pair.1, pair.2)) := by
  simp only [sites, List.map_append, List.map_cons, List.map_nil, List.map_map,
    Function.comp_def, closePC, cleanupPC, show (0 : Val) = 0#64 from rfl, BitVec.zero_add]

private theorem translateFind (base target : Val) (xs : List (Val × Nat)) :
    (((xs.map fun a => (base + a.1, a.2)).find? (fun p => p.1 == base + target)).map Prod.snd) =
      (xs.find? (fun a => a.1 == target)).map Prod.snd := by
  induction xs with
  | nil => rfl
  | cons a tail ih =>
    obtain ⟨off, size⟩ := a
    have key : (base + off == base + target) = (off == target) := by
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq]
      constructor <;> intro h <;> bv_omega
    simp only [List.map_cons, List.find?_cons, key]
    split <;> simp_all

private theorem widthFound (s : Cpu) (site : Site) :
    fetchWidth s (site.pc s.rip) = some site.encoding.length := by
  unfold fetchWidth Site.pc
  rw [translatedSites, translateFind]
  cases site with
  | wrapper i => revert i; decide +kernel
  | thunkClose => decide +kernel
  | thunkCleanup => decide +kernel

theorem siteCanonical {access : Grants} {targets : ImportTargets} {c : Context} {s : Cpu}
    (entry : Entry access targets c s) (site : Site) : canonical (site.pc s.rip) = true := by
  have fits := siteFits s site
  have nonzero := positive site
  rw [basedAddress]
  exact (entry.codeGrant _ (siteSection s site) _ (by omega)).2


theorem subField {access : Grants} {targets : ImportTargets} {c : Context} {s : Cpu}
    (entry : Entry access targets c s) {r : Region} (field : r = socketField s ∨ r = lifecycleField s)
    {a : Val} (inside : r.Contains a) : (context s).Contains a := by
  rcases field with h | h
  · subst r
    obtain ⟨lo, hi⟩ := inside
    change (context s).base.toNat ≤ a.toNat at lo
    change a.toNat < (context s).base.toNat + 8 at hi
    exact ⟨lo, by change a.toNat < (context s).base.toNat + 64; omega⟩
  · subst r
    have valid := entry.valid (context s) (by simp)
    have size : (context s).base.toNat + 64 ≤ 2^64 := valid
    have start : ((context s).base + 16).toNat = (context s).base.toNat + 16 := by
      rw [BitVec.toNat_add]
      change (_ + 16) % 2 ^ 64 = _
      exact Nat.mod_eq_of_lt (by omega)
    obtain ⟨lo, hi⟩ := inside
    change ((context s).base + 16).toNat ≤ a.toNat at lo
    change a.toNat < ((context s).base + 16).toNat + 8 at hi
    rw [start] at lo hi
    exact ⟨by omega, by change a.toNat < (context s).base.toNat + 64; omega⟩

theorem keepByte {access : Grants} {targets : ImportTargets} {c : Context} {s : Cpu} {m : Mem}
    (entry : Entry access targets c s) (writes : Writes (allowedWrites s) s.mem m)
    (r : Region) (member : r ∈ codeRegions s ++ importRegions s ++ [returnSlot s])
    (addr : Val) (inside : r.Contains addr) : m.read addr = s.mem.read addr := by
  apply writes
  intro field inFields point
  have apart := entry.stable r member
  simp only [allowedWrites, List.mem_cons, List.not_mem_nil, or_false] at inFields
  rcases inFields with rfl | other
  · exact apart.1 addr inside point
  · exact apart.2 addr inside (subField entry other point)

private theorem siteBytes {access : Grants} {targets : ImportTargets} {c : Context} {s u : Cpu}
    (entry : Entry access targets c s) (writes : Writes (allowedWrites s) s.mem u.mem)
    (site : Site) (pc : u.rip = site.pc s.rip) :
    readBytes u.mem u.rip site.encoding.length = site.encoding := by
  let zone := site.section s
  have member : zone ∈ codeRegions s := siteSection s site
  have valid : zone.Valid := entry.valid _ (List.mem_append_left _ (List.mem_append_left _ member))
  have initial : readBytes s.mem zone.base zone.size = match site with
      | .wrapper _ => body
      | .thunkClose => closeThunk
      | .thunkCleanup => cleanupThunk := by
    cases site
    · exact entry.bodyLoaded
    · exact entry.closeLoaded
    · exact entry.cleanupLoaded
  have sub : ((readBytes s.mem zone.base zone.size).drop site.localOffset).take site.encoding.length =
      site.encoding := by
    rw [initial]
    cases site with
    | wrapper i => exact (bodyEncoding i).1
    | thunkClose => change (closeThunk.drop 0).take closeThunk.length = closeThunk; decide
    | thunkCleanup => change (cleanupThunk.drop 0).take cleanupThunk.length = cleanupThunk; decide
  apply Eq.trans (b := ((readBytes s.mem zone.base zone.size).drop site.localOffset).take site.encoding.length)
  · have extent : site.localOffset + site.encoding.length ≤ zone.size := siteFits s site
    apply List.ext_getElem
    · simp [readBytes]
      omega
    · intro j fit _
      have width : j < site.encoding.length := by simpa only [readBytes, List.length_map, List.length_range] using fit
      have inside : site.localOffset + j < zone.size := by omega
      simp only [readBytes, List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop, pc]
      rw [basedAddress, BitVec.add_assoc, ← BitVec.ofNat_add]
      have point := region_offset zone valid (site.localOffset + j) inside
      exact congrArg UInt8.ofBitVec
        (keepByte entry writes zone (List.mem_append_left _ (List.mem_append_left _ member)) _ point)
  · exact sub

inductive CertifiedReplay (entry : Cpu) (imports : ImportTargets) (replies : Replies) :
    Cpu → List Observation → List (Request × Completion) → Cpu → Prop
  | nil (s : Cpu) : CertifiedReplay entry imports replies s [] [] s
  | native {s t u : Cpu} {trace effects} (site : Site)
      (live : s.ms = none) (running : s.rip ≠ continuation entry)
      (apart : s.rip ≠ imports.close ∧ s.rip ≠ imports.cleanup)
      (mapped : ∃ r ∈ codeRegions entry, r.Contains s.rip)
      (width : fetchWidth entry s.rip = some site.instruction.len)
      (fetched : fetch entry s = some site.instruction)
      (retired : step site.instruction s = t)
      (tail : CertifiedReplay entry imports replies t trace effects u) :
      CertifiedReplay entry imports replies s (observe s site.instruction :: trace) effects u
  | close {s u : Cpu} {trace effects}
      (live : s.ms = none) (pc : s.rip = imports.close)
      (tail : CertifiedReplay entry imports replies (replies.close.finish s) trace effects u) :
      CertifiedReplay entry imports replies s (observeAPI replies.close s (.closeSocket s.regs.rcx) :: trace)
        ((.closeSocket s.regs.rcx, replies.close.completion) :: effects) u
  | cleanup {s u : Cpu} {trace effects}
      (live : s.ms = none) (pc : s.rip = imports.cleanup)
      (tail : CertifiedReplay entry imports replies (replies.cleanup.finish s) trace effects u) :
      CertifiedReplay entry imports replies s (observeAPI replies.cleanup s .cleanup :: trace)
        ((.cleanup, replies.cleanup.completion) :: effects) u

theorem Replay.append {s u v w : Cpu} {targets : ImportTargets} {replies : Replies}
    {left right : List Observation} {first second : List (Discv5.ShellClose.Windows.Request ×
      Discv5.ShellClose.Windows.Completion)}
    (a : Replay s targets replies u left first v) (b : Replay s targets replies v right second w) :
    Replay s targets replies u (left ++ right) (first ++ second) w := by
  induction a with
  | nil => exact b
  | native i live running apart mapped fetched retired tail ih =>
    exact .native i live running apart mapped fetched retired (ih b)
  | close live atAPI tail ih => exact .close live atAPI (ih b)
  | cleanup live atAPI tail ih => exact .cleanup live atAPI (ih b)

theorem CertifiedReplay.append {s u v w : Cpu} {targets : ImportTargets} {replies : Replies}
    {left right : List Observation} {first second : List (Discv5.ShellClose.Windows.Request ×
      Discv5.ShellClose.Windows.Completion)}
    (a : CertifiedReplay s targets replies u left first v) (b : CertifiedReplay s targets replies v right second w) :
    CertifiedReplay s targets replies u (left ++ right) (first ++ second) w := by
  induction a with
  | nil => exact b
  | native i live running apart mapped width fetched retired tail ih =>
    exact .native i live running apart mapped width fetched retired (ih b)
  | close live atAPI tail ih => exact .close live atAPI (ih b)
  | cleanup live atAPI tail ih => exact .cleanup live atAPI (ih b)

theorem CertifiedReplay.erase {s u v : Cpu} {targets : ImportTargets} {replies : Replies}
    {events : List Observation} {effects : List (Discv5.ShellClose.Windows.Request × Discv5.ShellClose.Windows.Completion)}
    (path : CertifiedReplay s targets replies u events effects v) :
    Replay s targets replies u events effects v := by
  induction path with
  | nil => exact .nil _
  | native site live running apart mapped _ fetched retired _ ih =>
    exact .native site.instruction live running apart mapped fetched retired ih
  | close live atAPI _ ih => exact .close live atAPI ih
  | cleanup live atAPI _ ih => exact .cleanup live atAPI ih

theorem executeSite {access : Grants} {imports : ImportTargets} {c : Context} {replies : Replies}
    {s u v : Cpu} (entry : Entry access imports c s) (writes : Writes (allowedWrites s) s.mem u.mem)
    (site : Site) (pc : u.rip = site.pc s.rip) (live : u.ms = none)
    (retired : step site.instruction u = v) :
    CertifiedReplay s imports replies u [observe u site.instruction] [] v := by
  let zone := site.section s
  have member : zone ∈ codeRegions s := siteSection s site
  have all := List.mem_append_left [frame s, context s, returnSlot s]
    (List.mem_append_left (importRegions s) member)
  have inside : zone.Contains u.rip := by
    rw [pc, basedAddress]
    apply region_offset _ (entry.valid _ all)
    have fits : site.localOffset + site.encoding.length ≤ zone.size := siteFits s site
    have nonzero := positive site
    omega
  have away := entry.targetsOutside _ all
  have width : fetchWidth s u.rip = some site.encoding.length := pc ▸ widthFound s site
  have fetched : fetch s u = some site.instruction := by
    have loaded := siteBytes entry writes site pc
    simp [fetch, width, loaded, site.decoded.1, site.decoded.2]
  exact .native site live (fun h => away.2.2 (h ▸ inside))
    ⟨fun h => away.1 (h ▸ inside), fun h => away.2.1 (h ▸ inside)⟩
    ⟨zone, member, inside⟩ (site.decoded.2.symm ▸ width) fetched retired (.nil _)
end Discv5.ShellClose.X86_64.Windows
