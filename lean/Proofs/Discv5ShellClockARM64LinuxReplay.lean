import Models.Discv5ShellClockARM64LinuxSpec
import Proofs.Discv5BucketARM64Saved
import Proofs.Discv5ENREndpointARM64Memory

namespace Discv5.ShellClock.ARM64.Linux

open Arm64 Discv5.Baseline
open Discv5.ShellClock.RISCV64.Linux (RandomReply)

theorem fetch_at (reply : RandomReply) {base : Address} {m : Memory}
    (loaded : ImageLoaded base m) (site : Fin 24) :
    (program base reply).fetchMem m (sitePC base site.val) = some instructions[site.val]! := by
  obtain ⟨aligned, exec, code⟩ := loaded site
  have decodeOne : ∀ i : Fin 24, decode words[i.val]! = some instructions[i.val]! := by decide +kernel
  have absent : (program base reply).externAt? (sitePC base site.val) = none := rfl
  simp only [Program.fetchMem, absent, Option.isSome_none, Bool.false_eq_true, ite_false,
    aligned, ne_self_iff_false, exec, Bool.not_true, code, decodeOne site]

theorem image_from_code_cells {initial : State} (entry : Entry initial) {m : Memory}
    (same : ∀ a, (code initial).Contains a → m.cells a = initial.mem.cells a) : ImageLoaded initial.pc m := by
  intro site
  obtain ⟨aligned, exec, encoded⟩ := entry.image site
  have bytes (j : Nat) (hj : j < 4) :
      m.cells (sitePC initial.pc site.val + BitVec.ofNat 64 j) =
        initial.mem.cells (sitePC initial.pc site.val + BitVec.ofNat 64 j) := by
    apply same
    have fit : 4 * site.val + j < (code initial).size := by
      change 4 * site.val + j < 96
      have := site.isLt
      omega
    have inside := Discv5.Bucket.ARM64.offset_in entry.codeValid fit
    simpa only [sitePC, BitVec.ofNat_add, BitVec.add_assoc] using inside
  exact ⟨aligned, (Discv5.ENREndpoint.ARM64.allPerm_same _ _ _ bytes).trans exec,
    (Discv5.ENREndpoint.ARM64.read32_same _ bytes).trans encoded⟩

theorem retire {initial current next : State} (reply : RandomReply) (entry : Entry initial)
    (site : Fin 24) (loaded : ImageLoaded initial.pc current.mem)
    (running : current.status = .Running) (atSite : current.pc = sitePC initial.pc site.val)
    (step : (program initial.pc reply).evalInst instructions[site.val]! current = next) :
    Replay initial.pc (continuation initial) reply current [observe reply current instructions[site.val]!] next := by
  have before : current.pc ≠ continuation initial := by
    intro equal
    apply entry.returnOutside.1
    rw [← equal, atSite]
    apply Discv5.Bucket.ARM64.offset_in entry.codeValid
    change 4 * site.val < 96
    have := site.isLt
    omega
  have fetched : (program initial.pc reply).fetchMem current.mem current.pc = some instructions[site.val]! := by
    rw [atSite]
    exact fetch_at reply loaded site
  exact .next site running before atSite fetched (step ▸ .done _)

theorem Replay.append {base stop : Address} {reply : RandomReply} {s t u : State}
    {before after : List Observation}
    (head : Replay base stop reply s before t) (tail : Replay base stop reply t after u) :
    Replay base stop reply s (before ++ after) u := by
  induction head with
  | done => exact tail
  | next site live inside position fetch _ ih =>
    exact .next site live inside position fetch (ih tail)

end Discv5.ShellClock.ARM64.Linux
