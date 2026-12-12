import Proofs.Discv5ShellCloseARM64MacOSMemory
import Requirements.Discv5ShellCloseARM64Windows

namespace Discv5.ShellClose.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.ShellClose.Windows (Context Completion Request)
open Discv5.ShellSockaddr.ARM64 (Within)
open Discv5.ShellClose.ARM64.MacOS (Writes write64_writes loaded_after permitted_slice)
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.Bucket.ARM64 (offset_in)

def bodyRegion (s : State) : Region := ⟨s.pc, 4 * words.length⟩
theorem frameContains (s : State) (valid : (frame s).Valid) {a : Address}
    (point : Within (frame s).base (frame s).size a) : (frame s).Contains a := by
  obtain ⟨i, bound, rfl⟩ := point
  exact offset_in valid bound

theorem writableContextContains {targets : ImportTargets} {c : Context} {s : State}
    (entry : Entry targets c s) {r : Region} (field : r = socketField s ∨ r = lifecycleField s)
    {a : Address} (point : Within r.base r.size a) : (context s).Contains a := by
  have valid := entry.valid (context s) (by simp)
  rcases field with rfl | rfl
  · obtain ⟨i, bound, rfl⟩ := point
    exact offset_in valid (show i < (context s).size from by have : i < 8 := bound; show i < 64; omega)
  · obtain ⟨i, bound, rfl⟩ := point
    have fit : 16 + i < (context s).size := by have : i < 8 := bound; show 16 + i < 64; omega
    simpa only [BitVec.ofNat_add, ← BitVec.add_assoc] using (offset_in valid fit)

theorem keepLoaded {targets : ImportTargets} {c : Context} {s : State} {m : Memory}
    (entry : Entry targets c s) (writes : Writes (allowedWrites s) s.mem m)
    {code : List (BitVec 32)} {base : Address}
    (region : Region.mk base (4 * code.length) ∈ codeRegions s)
    (loaded : Loaded code base s.mem) : Loaded code base m := by
  have inLayout : Region.mk base (4 * code.length) ∈ codeRegions s ++ importRegions s ++ [frame s, context s] := by
    simp only [List.mem_append]
    exact Or.inl (Or.inl region)
  apply loaded_after writes (entry.valid _ inLayout) _ loaded
  intro r w a inCode written
  have apart := entry.stable (Region.mk base (4 * code.length)) (List.mem_append_left _ region)
  simp only [allowedWrites, List.mem_cons, List.not_mem_nil, or_false] at w
  rcases w with rfl | field
  · exact apart.1 a inCode (frameContains s (entry.valid _ (by simp)) written)
  · exact apart.2 a inCode (writableContextContains entry field written)

def nativeInstructions : List Instr :=
  instructions ++ thunkInstructions 0xb90 ++ thunkInstructions 0xb68

inductive CertifiedReplay (entry : State) (imports : ImportTargets) (replies : Replies) :
    State → List Observation → List (Request × Completion) → State → Prop
  | nil (s : State) : CertifiedReplay entry imports replies s [] [] s
  | native {s t u : State} {trace effects} (i : Instr) (known : i ∈ nativeInstructions)
      (live : s.status = .Running) (running : s.pc ≠ continuation entry)
      (apart : s.pc ≠ imports.close ∧ s.pc ≠ imports.cleanup)
      (mapped : ∃ r ∈ codeRegions entry, r.Contains s.pc)
      (executable : s.mem.canExec s.pc 4 = true)
      (fetched : decode (s.mem.read32 s.pc) = some i)
      (step : (program entry.pc).evalInst i s = t)
      (tail : CertifiedReplay entry imports replies t trace effects u) :
      CertifiedReplay entry imports replies s (observe s i :: trace) effects u
  | close {s u : State} {trace effects}
      (live : s.status = .Running) (pc : s.pc = imports.close)
      (tail : CertifiedReplay entry imports replies (replies.close.finish s) trace effects u) :
      CertifiedReplay entry imports replies s
        (⟨s.pc, none, none, some (.closeSocket (s.readReg64 .x0))⟩ :: trace)
        ((.closeSocket (s.readReg64 .x0), replies.close.completion) :: effects) u
  | cleanup {s u : State} {trace effects}
      (live : s.status = .Running) (pc : s.pc = imports.cleanup)
      (tail : CertifiedReplay entry imports replies (replies.cleanup.finish s) trace effects u) :
      CertifiedReplay entry imports replies s
        (⟨s.pc, none, none, some .cleanup⟩ :: trace)
        ((.cleanup, replies.cleanup.completion) :: effects) u

theorem Replay.append {s u v w : State} {targets : ImportTargets} {replies : Replies}
    {left right : List Observation} {first second : List (Request × Completion)}
    (a : Replay s targets replies u left first v) (b : Replay s targets replies v right second w) :
    Replay s targets replies u (left ++ right) (first ++ second) w := by
  induction a with
  | nil => exact b
  | native i live running apart mapped executable fetched retired tail ih =>
    exact .native i live running apart mapped executable fetched retired (ih b)
  | close live atAPI tail ih => exact .close live atAPI (ih b)
  | cleanup live atAPI tail ih => exact .cleanup live atAPI (ih b)

theorem CertifiedReplay.append {s u v w : State} {targets : ImportTargets} {replies : Replies}
    {left right : List Observation} {first second : List (Request × Completion)}
    (a : CertifiedReplay s targets replies u left first v) (b : CertifiedReplay s targets replies v right second w) :
    CertifiedReplay s targets replies u (left ++ right) (first ++ second) w := by
  induction a with
  | nil => exact b
  | native i known live running apart mapped executable fetched retired tail ih =>
    exact .native i known live running apart mapped executable fetched retired (ih b)
  | close live atAPI tail ih => exact .close live atAPI (ih b)
  | cleanup live atAPI tail ih => exact .cleanup live atAPI (ih b)

theorem CertifiedReplay.erase {s u v : State} {targets : ImportTargets} {replies : Replies}
    {events : List Observation} {effects : List (Request × Completion)}
    (path : CertifiedReplay s targets replies u events effects v) :
    Replay s targets replies u events effects v := by
  induction path with
  | nil => exact .nil _
  | native i _ live running apart mapped executable fetched retired _ ih =>
    exact .native i live running apart mapped executable fetched retired ih
  | close live atAPI _ ih => exact .close live atAPI ih
  | cleanup live atAPI _ ih => exact .cleanup live atAPI ih

theorem executeMain {imports : ImportTargets} {c : Context} {replies : Replies}
    {s u t : State} (entry : Entry imports c s) (written : Writes (allowedWrites s) s.mem u.mem)
    (site : Fin words.length) (pc : u.pc = sitePC s.pc site.val)
    (running : u.status = .Running) (retired : (program s.pc).evalInst instructions[site.val]! u = t) :
    CertifiedReplay s imports replies u [observe u instructions[site.val]!] [] t := by
  have bodyShape : bodyRegion s = ⟨s.pc, words.length * 4⟩ := by
    unfold bodyRegion
    rw [Nat.mul_comm]
  have member : bodyRegion s ∈ codeRegions s := by simp [codeRegions, bodyShape]
  have loaded := keepLoaded entry written member entry.bodyLoaded site
  have inside : (bodyRegion s).Contains u.pc := by
    rw [pc]
    apply offset_in (entry.valid (bodyRegion s) (List.mem_append_left _ (List.mem_append_left _ member)))
    change 4 * site.val < 4 * words.length
    omega
  have outside := entry.targetsOutside (bodyRegion s) (List.mem_append_left _ (List.mem_append_left _ member))
  have notClose : u.pc ≠ imports.close := fun h => outside.1 (h ▸ inside)
  have notCleanup : u.pc ≠ imports.cleanup := fun h => outside.2.1 (h ▸ inside)
  have notReturn : u.pc ≠ continuation s := fun h => outside.2.2 (h ▸ inside)
  have value : decode words[site.val] = some instructions[site.val]! := by
    have h := congrArg (fun (rows : List (Option Instr)) => rows[site.val]?) all_decode
    simp only [List.getElem?_map, List.getElem?_eq_getElem site.isLt, Option.map_some] at h
    have length : instructions.length = words.length := by
      simpa only [List.length_map] using (congrArg List.length all_decode).symm
    simp only [List.getElem?_eq_getElem (by rw [length]; exact site.isLt), Option.map_some,
      Option.some.injEq] at h
    simpa only [getElem!_pos instructions site.val (by rw [length]; exact site.isLt)] using h
  have instructionsLength : instructions.length = words.length := by
    simpa only [List.length_map] using (congrArg List.length all_decode).symm
  have known : instructions[site.val]! ∈ nativeInstructions := by
    simp only [nativeInstructions, List.mem_append]
    exact Or.inl (Or.inl (by rw [getElem!_pos instructions _ (by rw [instructionsLength]; exact site.isLt)]; exact List.getElem_mem _))
  refine .native _ known running notReturn ⟨notClose, notCleanup⟩ ⟨_, member, inside⟩ ?_ ?_ retired (.nil _)
  · rw [pc]; exact loaded.2.1
  · rw [pc, loaded.2.2]; exact value

theorem widenStack (s : State) {off width : Nat} (fit : off + width ≤ 64)
    {a : Address} (inside : Within ((frame s).base + BitVec.ofNat 64 off) width a) :
    Within (frame s).base (frame s).size a := by
  obtain ⟨i, bound, atByte⟩ := inside
  refine ⟨off + i, by change off + i < 64; omega, ?_⟩
  simpa only [BitVec.ofNat_add, BitVec.add_assoc] using atByte

theorem stackWrite (s : State) (m : Memory) {off : Nat} (value : Address) (fit : off + 8 ≤ 64) :
    Writes (allowedWrites s) m (m.write64 ((frame s).base + BitVec.ofNat 64 off) value) := by
  apply (write64_writes m _ _).widen
  intro r member a inside
  simp only [List.mem_singleton] at member
  subst r
  exact ⟨frame s, by simp [allowedWrites], widenStack s fit inside⟩

theorem stackWritable {imports : ImportTargets} {c : Context} {s : State} {m : Memory}
    (entry : Entry imports c s) (same : ∀ a, m.perm a = s.mem.perm a)
    {off width : Nat} (fit : off + width ≤ 64) :
    m.canWrite ((frame s).base + BitVec.ofNat 64 off) width = true :=
  permitted_slice same _ _ fit entry.frameWritable

end Discv5.ShellClose.ARM64.Windows
