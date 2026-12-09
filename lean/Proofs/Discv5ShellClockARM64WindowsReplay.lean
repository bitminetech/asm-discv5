import Models.Discv5ShellClockARM64WindowsSpec
import Proofs.Discv5BucketARM64Saved
import Proofs.Discv5ENREndpointARM64Memory

namespace Discv5.ShellClock.ARM64.Windows
open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded)
set_option maxRecDepth 5000
set_option maxHeartbeats 2500000

theorem fetch_at {base : Address} {m : Memory} (loaded : Loaded words base m) (site : Fin 23) :
    (program base).fetchMem m (sitePC base site.val) = some instructions[site.val]! := by
  let actual : Fin words.length := ⟨site.val, by simp [words]⟩
  obtain ⟨aligned, exec, code⟩ := loaded actual
  change (sitePC base site.val).toNat % 4 = 0 at aligned
  change m.canExec (sitePC base site.val) 4 = true at exec
  have encoded : m.read32 (sitePC base site.val) = words[site.val]! := by
    simpa [actual, sitePC, Discv5.ShellNow.ARM64.System.sitePC, getElem!_pos, site.isLt, words] using code
  have decodeOne : ∀ i : Fin 23, decode words[i.val]! = some instructions[i.val]! := by decide +kernel
  have absent : (program base).externAt? (sitePC base site.val) = none := rfl
  simp only [Program.fetchMem, absent, Option.isSome_none, Bool.false_eq_true, ite_false,
    aligned, ne_self_iff_false, exec, Bool.not_true, Bool.false_eq_true, ite_false, encoded, decodeOne site]

theorem fetch_import {base : Address} {m : Memory} (loaded : Loaded importWords (importPC base) m) (site : Fin 3) :
    (Program.ofWords (importPC base) importWords [] noSyscalls).fetchMem m
      (sitePC (importPC base) site.val) = some importInstructions[site.val]! := by
  let actual : Fin importWords.length := ⟨site.val, by simp [importWords]⟩
  obtain ⟨aligned, exec, code⟩ := loaded actual
  change (sitePC (importPC base) site.val).toNat % 4 = 0 at aligned
  change m.canExec (sitePC (importPC base) site.val) 4 = true at exec
  have encoded : m.read32 (sitePC (importPC base) site.val) = importWords[site.val]! := by
    simpa [actual, sitePC, Discv5.ShellNow.ARM64.System.sitePC, getElem!_pos, site.isLt, importWords] using code
  have decodeOne : ∀ i : Fin 3, decode importWords[i.val]! = some importInstructions[i.val]! := by decide +kernel
  have absent : (Program.ofWords (importPC base) importWords [] noSyscalls).externAt?
      (sitePC (importPC base) site.val) = none := rfl
  simp only [Program.fetchMem, absent, Option.isSome_none, Bool.false_eq_true, ite_false,
    aligned, ne_self_iff_false, exec, Bool.not_true, Bool.false_eq_true, ite_false, encoded, decodeOne site]

theorem retire_import {clockAPI rngAPI : Address} {initial current next : State} (reply : RandomCompletion)
    (entry : Entry clockAPI rngAPI initial) (site : Fin 3)
    (loaded : Loaded importWords (importPC initial.pc) current.mem)
    (running : current.status = .Running) (atSite : current.pc = sitePC (importPC initial.pc) site.val)
    (step : (Program.ofWords (importPC initial.pc) importWords [] noSyscalls).evalInst importInstructions[site.val]! current = next) :
    Replay initial.pc (continuation initial) rngAPI (destination initial) reply current
      [observe current importInstructions[site.val]!] next := by
  have before : current.pc ≠ continuation initial := by
    intro equal
    apply entry.returnOutside.2.2.1
    rw [← equal, atSite]
    apply Discv5.Bucket.ARM64.offset_in entry.importValid
    change 4 * site.val < 12
    have := site.isLt
    omega
  have fetched := fetch_import loaded site
  rw [← atSite] at fetched
  exact .thunk site running before atSite fetched (step ▸ .done _)

theorem image_from_code_cells {clockAPI rngAPI : Address} {initial : State} (entry : Entry clockAPI rngAPI initial) {m : Memory}
    (same : ∀ a, (code initial).Contains a → m.cells a = initial.mem.cells a) : Loaded words initial.pc m := by
  intro site
  obtain ⟨aligned, exec, encoded⟩ := entry.main site
  have bytes (j : Nat) (hj : j < 4) :
      m.cells (sitePC initial.pc site.val + BitVec.ofNat 64 j) =
        initial.mem.cells (sitePC initial.pc site.val + BitVec.ofNat 64 j) := by
    apply same
    have fit : 4 * site.val + j < (code initial).size := by
      change 4 * site.val + j < 92
      have := site.isLt
      simp only [words, List.length_cons, List.length_nil] at this
      omega
    have inside := Discv5.Bucket.ARM64.offset_in entry.codeValid fit
    simpa only [code, sitePC, BitVec.ofNat_add, BitVec.add_assoc] using inside
  exact ⟨aligned, (Discv5.ENREndpoint.ARM64.allPerm_same _ _ _ bytes).trans exec,
    (Discv5.ENREndpoint.ARM64.read32_same _ bytes).trans encoded⟩

theorem retire {clockAPI rngAPI : Address} {initial current next : State} (reply : RandomCompletion)
    (entry : Entry clockAPI rngAPI initial) (site : Fin 23) (loaded : Loaded words initial.pc current.mem)
    (running : current.status = .Running) (atSite : current.pc = sitePC initial.pc site.val)
    (step : (program initial.pc).evalInst instructions[site.val]! current = next) :
    Replay initial.pc (continuation initial) rngAPI (destination initial) reply current
      [observe current instructions[site.val]!] next := by
  have before : current.pc ≠ continuation initial := by
    intro equal
    apply entry.returnOutside.1
    rw [← equal, atSite]
    apply Discv5.Bucket.ARM64.offset_in entry.codeValid
    change 4 * site.val < 92
    have := site.isLt
    omega
  have fetched : (program initial.pc).fetchMem current.mem current.pc = some instructions[site.val]! := by
    rw [atSite]
    exact fetch_at loaded site
  exact .ordinary site running before atSite fetched (step ▸ .done _)

theorem Replay.append {base stop api dest : Address} {reply : RandomCompletion} {s t u : State}
    {before after : List Observation}
    (head : Replay base stop api dest reply s before t) (tail : Replay base stop api dest reply t after u) :
    Replay base stop api dest reply s (before ++ after) u := by
  induction head with
  | done => exact tail
  | ordinary site live inside position fetch _ ih => exact .ordinary site live inside position fetch (ih tail)
  | thunk site live inside position fetch _ ih => exact .thunk site live inside position fetch (ih tail)
  | boundary live inside api link args _ ih => exact .boundary live inside api link args (ih tail)
end Discv5.ShellClock.ARM64.Windows
