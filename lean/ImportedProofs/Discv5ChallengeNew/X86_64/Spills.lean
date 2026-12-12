import ImportedProofs.Discv5ChallengeNew.X86_64.Function

namespace Discv5.ChallengeNew.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Discv5.Reseed.X86_64 (read_word_congr)

def spill (s : Cpu) (n : Nat) : Region :=
  ⟨s.regs.rsp - BitVec.ofNat 64 (8 * n), 8⟩

def pushedRegister : Fin 6 → GPR
  | 0 => .rbx
  | 1 => .rbp
  | 2 => .r12
  | 3 => .r13
  | 4 => .r14
  | 5 => .r15

theorem spillNat {s : Cpu} {sha d a} (entry : Entry s sha d a) {n : Nat} (small : n ≤ 6) :
    (spill s n).base.toNat = s.regs.rsp.toNat - 8 * n := by
  have room := entry.frameAvailable
  have bound : 8 * n < 2 ^ 64 := by omega
  have fits : (BitVec.ofNat 64 (8 * n)).toNat ≤ s.regs.rsp.toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
    omega
  change (s.regs.rsp - BitVec.ofNat 64 (8 * n)).toNat = _
  rw [BitVec.toNat_sub_of_le fits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]

theorem spillStack {s : Cpu} {sha d a} (entry : Entry s sha d a) {n : Nat}
    (positive : 1 ≤ n) (small : n ≤ 6) {p : Val} (here : (spill s n).Contains p) :
    (stackBytes s).Contains p := by
  have room := entry.frameAvailable
  have floor : (728#64 : Val).toNat ≤ s.regs.rsp.toNat := room
  change (s.regs.rsp - 728#64).toNat ≤ p.toNat ∧ p.toNat < (s.regs.rsp - 728#64).toNat + 728
  have location : (spill s n).base.toNat ≤ p.toNat ∧ p.toNat < (spill s n).base.toNat + 8 := here
  rw [spillNat entry small] at location
  rw [BitVec.toNat_sub_of_le floor]
  change s.regs.rsp.toNat - 728 ≤ p.toNat ∧ p.toNat < s.regs.rsp.toNat - 728 + 728
  omega

private theorem savedApart {s : Cpu} {sha d a} (entry : Entry s sha d a)
    {n k : Nat} (npos : 1 ≤ n) (nsmall : n ≤ 6) (kpos : 1 ≤ k) (ksmall : k ≤ 6)
    (distinct : n ≠ k) : (spill s n).Disjoint (spill s k) := by
  rintro p ⟨left, right⟩
  have lx : (spill s n).base.toNat ≤ p.toNat ∧ p.toNat < (spill s n).base.toNat + 8 := left
  have rx : (spill s k).base.toNat ≤ p.toNat ∧ p.toNat < (spill s k).base.toNat + 8 := right
  rw [spillNat entry nsmall] at lx
  rw [spillNat entry ksmall] at rx
  have room := entry.frameAvailable
  omega

private def pushWords (s : Cpu) : Nat → Mem
  | 0 => s.mem
  | k + 1 => (pushWords s k).writeSize .q (spill s (k + 1)).base
      (if fits : k < 6 then s.regs.get (pushedRegister ⟨k, fits⟩) else 0#64)

private theorem pushWords_exact (s : Cpu) : pushWords s 6 = pushSaves s := rfl

theorem prologue_spill {s : Cpu} {sha d a} (entry : Entry s sha d a) (i : Fin 6) :
    (executeLinear prologue s).mem.readSize .q (spill s (i.val + 1)).base =
      s.regs.get (pushedRegister i) := by
  rw [(prologue_state s entry.live).2.2.2.2.1, ← pushWords_exact]
  have word (k : Nat) (reached : i.val < k) (ceiling : k ≤ 6) :
      (pushWords s k).readSize .q (spill s (i.val + 1)).base = s.regs.get (pushedRegister i) := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hit : k = i.val
      · subst k
        rw [pushWords, dif_pos i.isLt, Discv5.Bucket.X86_64.read_write_word]
      · rw [pushWords]
        have valid := (save_region entry (n := k+1) (by omega) ceiling).1
        have readFit := (save_region entry (n := i.val+1) (by omega) (by omega)).1
        have away := savedApart entry (n := k+1) (k := i.val+1) (by omega)
          ceiling (by omega) (by omega) (by omega)
        refine ((word_write_frame _ _ 8 _ .q rfl valid).word _ (fun j bound => ?_)).trans (ih (by omega) (by omega))
        have atSpill := caller_region_contains_offset (spill s (i.val+1)) readFit j bound
        simpa [InRegions] using (fun other => away _ ⟨other, atSpill⟩)
  exact word 6 i.isLt (by decide)

private theorem foreignStackBelow {s : Cpu} {sha d a} (entry : Entry s sha d a)
    {r : Region} (chosen : r = callSlot s ∨ r = randomStack s ∨ r = findStack s)
    {p : Val} (here : r.Contains p) : p.toNat < s.regs.rsp.toNat - 48 := by
  have room := entry.frameAvailable
  have floor : (728#64 : Val).toNat ≤ s.regs.rsp.toNat := room
  have floorCall : (64#64 : Val).toNat ≤ s.regs.rsp.toNat := by change 64 ≤ _; omega
  have floorFind : (128#64 : Val).toNat ≤ s.regs.rsp.toNat := by change 128 ≤ _; omega
  rcases chosen with rfl | rfl | rfl
  · change _ ∧ p.toNat < (s.regs.rsp - 64#64).toNat + 8 at here
    rw [BitVec.toNat_sub_of_le floorCall] at here
    change _ ∧ p.toNat < s.regs.rsp.toNat - 64 + 8 at here
    omega
  · change _ ∧ p.toNat < (s.regs.rsp - 728#64).toNat + 664 at here
    rw [BitVec.toNat_sub_of_le floor] at here
    change _ ∧ p.toNat < s.regs.rsp.toNat - 728 + 664 at here
    omega
  · change _ ∧ p.toNat < (s.regs.rsp - 128#64).toNat + 64 at here
    rw [BitVec.toNat_sub_of_le floorFind] at here
    change _ ∧ p.toNat < s.regs.rsp.toNat - 128 + 64 at here
    omega

theorem Execution.saved_spill {s t : Cpu} {sha d a} (entry : Entry s sha d a)
    (run : Execution s sha d a t) (index : Fin 6) :
    run.stored.mem.readSize .q (spill s (index.val + 1)).base = s.regs.get (pushedRegister index) := by
  let saved := spill s (index.val + 1)
  have ceiling : index.val + 1 ≤ 6 := by have := index.isLt; omega
  have valid := (save_region entry (n := index.val + 1) (by omega) ceiling).1
  have savedHere (j : Nat) (bounded : j < 8) :
      saved.Contains (saved.base + BitVec.ofNat 64 j) :=
    caller_region_contains_offset saved valid j bounded
  have wholeStack (j : Nat) (bounded : j < 8) :
      (stackBytes s).Contains (saved.base + BitVec.ofNat 64 j) :=
    spillStack entry (by omega) ceiling (savedHere j bounded)
  have awaySP (j : Nat) (bounded : j < 8) (r : Region)
      (foreign : r = callSlot s ∨ r = randomStack s ∨ r = X86_64.findStack s) :
      ¬r.Contains (saved.base + BitVec.ofNat 64 j) := by
    intro h
    have below := foreignStackBelow entry foreign h
    have place : saved.base.toNat ≤ (saved.base + BitVec.ofNat 64 j).toNat := (savedHere j bounded).1
    rw [show saved.base.toNat = s.regs.rsp.toNat - 8 * (index.val + 1) from spillNat entry ceiling] at place
    omega
  have awayCounter (j : Nat) (bounded : j < 8) :
      ¬(counterBytes s).Contains (saved.base + BitVec.ofNat 64 j) :=
    fun h => entry.stackCounter _ ⟨wholeStack j bounded, h⟩
  have awaySlot (j : Nat) (bounded : j < 8) (off width : Nat)
      (nonempty : 0 < width) (fits : off + width ≤ 135) :
      ¬(part (writtenSlot s) off width).Contains (saved.base + BitVec.ofNat 64 j) := by
    intro h
    have body := part_contained (written_slot_valid entry) (by change off < 135; omega) fits h
    have bodyNat := body.2
    change (saved.base + BitVec.ofNat 64 j).toNat < (challenge s).toNat + 135 at bodyNat
    apply entry.stackSlot _ ⟨wholeStack j bounded, body.1, ?_⟩
    change (saved.base + BitVec.ofNat 64 j).toNat < (challenge s).toNat + 136
    omega
  have noCall (j : Nat) (h : j < 8) := awaySP j h (callSlot s) (.inl rfl)
  have noRand (j : Nat) (h : j < 8) := awaySP j h (randomStack s) (.inr (.inl rfl))
  have noFind (j : Nat) (h : j < 8) := awaySP j h (X86_64.findStack s) (.inr (.inr rfl))
  have noWrite (j : Nat) (h : j < 8) (off width : Nat) (without : 0 < width ∧ off + width ≤ 135) :=
    awaySlot j h off width without.1 without.2
  obtain ⟨endpoint, iv, protocol, nonce, idNonce, find, store⟩ := run.memory_path entry
  have sender := (enter_write entry (first_work entry).stack (copyBase s.rip)).append
    (copy_write entry run.senderCall run.senderRun)
  have p0 := sender.word saved.base (fun j h => by
    simpa [InRegions] using And.intro (noCall j h) (noWrite j h 0 32 (by decide)))
  have p1 := endpoint.word saved.base (fun j h => by
    simpa [InRegions] using And.intro (noCall j h) (noWrite j h 32 32 (by decide)))
  have p2 := iv.word saved.base (fun j h => by
    simpa [InRegions] using And.intro (noWrite j h 64 8 (by decide))
      ⟨noCall j h, noRand j h, awayCounter j h, noWrite j h 72 16 (by decide)⟩)
  have p3 := protocol.word saved.base (fun j h => by
    simpa [InRegions] using And.intro (noCall j h) (noWrite j h 88 6 (by decide)))
  have p4 := nonce.word saved.base (fun j h => by
    simpa [InRegions, headerWrites] using
      ⟨noWrite j h 94 1 (by decide), noWrite j h 95 1 (by decide), noWrite j h 96 1 (by decide),
        noCall j h, noWrite j h 97 12 (by decide)⟩)
  have p5 := idNonce.word saved.base (fun j h => by
    simpa [InRegions, authWrites] using
      ⟨noWrite j h 109 1 (by decide), noWrite j h 110 1 (by decide), noCall j h,
        noRand j h, awayCounter j h, noWrite j h 111 16 (by decide)⟩)
  have p6 := find.word saved.base (fun j h => by simpa [InRegions] using And.intro (noCall j h) (noFind j h))
  have p7 := store.word saved.base (fun j h => by
    simpa [InRegions] using And.intro (noCall j h) (noWrite j h 127 8 (by decide)))
  exact (((((((p7.trans p6).trans p5).trans p4).trans p3).trans p2).trans p1).trans p0).trans
    (prologue_spill entry index)

end Discv5.ChallengeNew.X86_64
