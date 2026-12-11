import Proofs.Discv5ShellSendARM64MacOSNativePeer

namespace Discv5.ShellSend.ARM64.MacOS

open Arm64 Discv5.Baseline
open Discv5.ShellSockaddr.ARM64 (Segment Completed)
open Discv5.ENREndpoint.ARM64 (allPerm_same read32_same)

set_option maxRecDepth 6500

def PeerByte (loader : Loader) (s : State) (act : Action) (a : Address) : Prop :=
  ¬covers (inputRegions loader s act) a ∧ ¬covers (outputRegions loader s) a

def StableText (s u : State) : Prop :=
  ∀ a, covers (executableRegions s) a → u.mem.cells a = s.mem.cells a

private theorem childLoaded {loader table socket act s t} (entry : Entry loader table socket act s)
    (stable : StableText s t) : Discv5.ShellSockaddr.ARM64.ImageLoaded .macos (childBase s.pc) t.mem := by
  intro i
  obtain ⟨aligned, execute, word⟩ := entry.childImage i
  have same (j : Nat) (fits : j < 4) :
      t.mem.cells (Discv5.ShellSockaddr.ARM64.sitePC (childBase s.pc) i.val + BitVec.ofNat 64 j) =
        s.mem.cells (Discv5.ShellSockaddr.ARM64.sitePC (childBase s.pc) i.val + BitVec.ofNat 64 j) :=
    stable _ ⟨childCode s, by simp [executableRegions], offset_span entry.childCodeValid (off := 4 * i.val) (width := 4) (by
      change 4 * i.val + 4 ≤ 164
      have h := i.isLt
      change i.val < 41 at h
      omega) j fits⟩
  exact ⟨aligned, (allPerm_same _ _ _ same).trans execute, (read32_same _ same).trans word⟩

private theorem fetchedAligned {p : Program} {m : Memory} {pc : Address} {i : Instr}
    (chosen : p.fetchMem m pc = some i) : pc.toNat % 4 = 0 := by
  by_cases aligned : pc.toNat % 4 = 0
  · exact aligned
  · simp [Program.fetchMem, aligned] at chosen

theorem childExact {loader table socket act s u} (entry : Entry loader table socket act s)
    (stable : StableText s u) {ins : Instr}
    (chosen : (Discv5.ShellSockaddr.ARM64.program .macos (childBase s.pc)).fetchMem u.mem u.pc = some ins)
    (inside : (childCode s).Contains u.pc) :
    ∃ i : Fin Discv5.ShellSockaddr.Profile.macos.words.length,
      ins = (Discv5.ShellSockaddr.ARM64.instructions .macos)[i.val]! := by
  have aligned := fetchedAligned chosen
  have childAligned := (entry.childImage ⟨0, by decide⟩).1
  change (childBase s.pc + 0#64).toNat % 4 = 0 at childAligned
  rw [BitVec.add_zero] at childAligned
  let n := u.pc.toNat - (childBase s.pc).toNat
  have left := inside.1
  have right := inside.2
  change (childBase s.pc).toNat ≤ u.pc.toNat at left
  change u.pc.toNat < (childBase s.pc).toNat + 164 at right
  have nlt : n < 164 := by dsimp [n]; omega
  have multiple : 4 * (n / 4) = n := by dsimp [n]; omega
  have here : Discv5.ShellSockaddr.ARM64.sitePC (childBase s.pc) (n / 4) = u.pc := by
    unfold Discv5.ShellSockaddr.ARM64.sitePC
    rw [multiple]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2^64)]
    have sum : (childBase s.pc).toNat + n = u.pc.toNat := by dsimp [n]; omega
    rw [sum, Nat.mod_eq_of_lt u.pc.isLt]
  let site : Fin (Discv5.ShellSockaddr.Profile.macos.words.length) :=
    ⟨n / 4, by change n / 4 < 41; omega⟩
  have found := Discv5.ShellSockaddr.ARM64.fetch_at (childLoaded entry stable) site
  change (Discv5.ShellSockaddr.ARM64.program .macos (childBase s.pc)).fetchMem u.mem
    (Discv5.ShellSockaddr.ARM64.sitePC (childBase s.pc) (n / 4)) = _ at found
  rw [here, chosen] at found
  exact ⟨site, Option.some.inj found⟩

theorem childAdmits (i : Fin Discv5.ShellSockaddr.Profile.macos.words.length) :
    Discv5.ShellSend.ARM64.Windows.admits (Discv5.ShellSockaddr.ARM64.instructions .macos)[i.val]! = true := by
  have all : ∀ i : Fin Discv5.ShellSockaddr.Profile.macos.words.length,
      Discv5.ShellSend.ARM64.Windows.admits (Discv5.ShellSockaddr.ARM64.instructions .macos)[i.val]! = true := by
    decide +kernel
  exact all i

theorem childObservationPC (ins : Instr) (s : State) : (Discv5.ShellSockaddr.ARM64.observe ins s).pc = s.pc := by
  unfold Discv5.ShellSockaddr.ARM64.observe
  split <;> rfl

theorem childText {loader table socket act s u} (entry : Entry loader table socket act s)
    (stable : StableText s u) (ins : Instr) (studied : Discv5.ShellSend.ARM64.Windows.admits ins = true)
    (grant : Grant loader s act (.child (Discv5.ShellSockaddr.ARM64.observe ins u))) :
    StableText s ((Discv5.ShellSockaddr.ARM64.program .macos (childBase s.pc)).evalInst ins u) := by
  intro p code
  refine (Discv5.ShellSend.ARM64.Windows.ordinaryKeep _ u p ins studied ?_).trans (stable p code)
  intro first width eq i fit same
  obtain ⟨⟨r, member, space⟩, _⟩ := grant.2.2.2 first width eq
  simp only [List.mem_singleton] at member
  subst r
  obtain ⟨text, member, code⟩ := code
  exact entry.disjointWrites (frame s) (by simp) text (List.mem_append_left _ (List.mem_append_left _ member))
    p code (same ▸ space i fit)

theorem childSegmentPeer {loader table socket act s u t events a}
    (entry : Entry loader table socket act s) (peer : PeerByte loader s act a)
    (byte : BitVec 8) (stable : StableText s u)
    (run : Segment .macos (childBase s.pc) (childReturn s.pc) u events t)
    (authority : ∀ event ∈ events, Grant loader s act (.child event)) :
    StableText s t ∧ Segment .macos (childBase s.pc) (childReturn s.pc)
      (patch u a byte) events (patch t a byte) := by
  induction run with
  | nil => exact ⟨stable, .nil _⟩
  | @next u t events ins live inside fetched rest ih =>
    let obs := Discv5.ShellSockaddr.ARM64.observe ins u
    have grant : Grant loader s act (.child obs) := authority _ List.mem_cons_self
    have contains : (childCode s).Contains u.pc := by
      have h := grant.1 0 (by decide)
      change (childCode s).Contains (obs.pc + 0#64) at h
      rw [BitVec.add_zero, childObservationPC] at h
      exact h
    obtain ⟨i, instr⟩ := childExact entry stable fetched contains
    have studied := instr.symm ▸ childAdmits i
    let native := Discv5.ShellSockaddr.ARM64.program .macos (childBase s.pc)
    have nextStable := childText entry stable ins studied grant
    have readAway : Discv5.ShellSend.ARM64.Windows.Away a obs.read := by
      intro first width eq i fit same
      exact peer.1 (grantedRead entry grant (.inr ⟨first, width, eq, i, fit, same.symm⟩))
    have writeAway : Discv5.ShellSend.ARM64.Windows.Away a obs.write := by
      intro first width eq i fit same
      exact peer.2 (grantedWrite entry grant ⟨first, width, eq, i, fit, same.symm⟩)
    have update : native.evalInst ins (patch u a byte) = patch (native.evalInst ins u) a byte :=
      Discv5.ShellSend.ARM64.Windows.scalarPatch native u a byte ins studied readAway writeAway
    have chosen : native.fetchMem (patch u a byte).mem (patch u a byte).pc = some ins := by
      apply Eq.trans (Discv5.ShellSend.ARM64.Windows.fetchPatch _ u a byte ?_) fetched
      intro i fit eq
      exact peer.1 (grantedRead entry grant (.inl ⟨i, fit, by rw [childObservationPC, eq]⟩))
    obtain ⟨finalStable, rest'⟩ := ih nextStable (fun e seen => authority e (List.mem_cons_of_mem _ seen))
    refine ⟨finalStable, ?_⟩
    rw [← Discv5.ShellSend.ARM64.Windows.ordinaryObservationPatch ins u a byte]
    exact .next live inside chosen (update ▸ rest')

end Discv5.ShellSend.ARM64.MacOS
