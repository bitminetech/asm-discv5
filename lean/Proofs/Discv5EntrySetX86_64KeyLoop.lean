import Proofs.Discv5EntrySetX86_64KeyStep
import Proofs.Discv5EntrySet

namespace Discv5.EntrySet.X86_64

open X86 Discv5.Baseline

set_option maxRecDepth 5500
set_option maxHeartbeats 1800000

structure KeyInput (m : Mem) where
  old : List UInt8
  new : List UInt8
  oldBase : Address
  newBase : Address
  oldBound : old.length ≤ 16
  newBound : new.length ≤ 16
  oldBytes : ∀ i (h : i < old.length), m.read (oldBase + BitVec.ofNat 64 i) = old[i].toBitVec
  newBytes : ∀ i (h : i < new.length), m.read (newBase + BitVec.ofNat 64 i) = new[i].toBitVec

structure KeyCursor {m : Mem} (keys : KeyInput m) (s : Cpu) (i : Nat) : Prop where
  oldBase : s.regs.r10 = keys.oldBase
  newBase : s.regs.rbp = keys.newBase
  oldSize : s.regs.r9 = BitVec.ofNat 64 keys.old.length
  newSize : s.regs.r12 = BitVec.ofNat 64 keys.new.length
  cursor : s.regs.rcx = BitVec.ofNat 64 i
  memory : s.mem = m

private theorem drop_compare {a b : List UInt8} {i : Nat}
    (left : i < a.length) (right : i < b.length) :
    keyScan (a.drop i) (b.drop i) =
      if a[i] < b[i] then .lt else if b[i] < a[i] then .gt else keyScan (a.drop (i+1)) (b.drop (i+1)) := by
  rw [List.drop_eq_getElem_cons left, List.drop_eq_getElem_cons right]
  rfl

def keyRetirement (base : Address) (leftBase rightBase : Address) (left right : List UInt8) (i : Nat) :
    Nat → List Event
  | 0 => if left.length ≤ i then [22,23,33,34].map (marked base) else [22,23,24,25].map (marked base)
  | n+1 =>
    let a := left[i]!
    let b := right[i]!
    ([22,23,24,25].map (marked base)) ++
      [.caller ⟨sitePC base 26,5,some (leftBase+BitVec.ofNat 64 i,1),none⟩,
       .caller ⟨sitePC base 27,5,some (rightBase+BitVec.ofNat 64 i,1),none⟩,
       marked base 28, marked base 29] ++
      (if a < b then [] else [marked base 30]) ++
      (if a = b then [marked base 31, marked base 32] ++ keyRetirement base leftBase rightBase left right (i+1) n else [])

private theorem reg_eq_size (n m : Nat) (h : n < 2^64) (k : m < 2^64) :
    (BitVec.ofNat 64 n = BitVec.ofNat 64 m) ↔ n = m := by
  rw [BitVec.toNat_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt k]

private theorem reg_le_size (n m : Nat) (h : n < 2^64) (k : m < 2^64) :
    (BitVec.ofNat 64 n ≤ BitVec.ofNat 64 m) ↔ n ≤ m := by
  change (BitVec.ofNat 64 n).toNat ≤ (BitVec.ofNat 64 m).toNat ↔ _
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt k]

def preservedKey (s t : Cpu) : Prop :=
  t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp ∧ t.regs.r12 = s.regs.r12 ∧
  t.regs.r13 = s.regs.r13 ∧ t.regs.r14 = s.regs.r14 ∧ t.regs.r15 = s.regs.r15 ∧
  t.regs.rsp = s.regs.rsp ∧ t.flags.df = s.flags.df

theorem preserved_trans {s u t : Cpu} (a : preservedKey s u) (b : preservedKey u t) :
    preservedKey s t := by
  rcases a with ⟨a1,a2,a3,a4,a5,a6,a7,a8⟩
  rcases b with ⟨b1,b2,b3,b4,b5,b6,b7,b8⟩
  exact ⟨b1.trans a1,b2.trans a2,b3.trans a3,b4.trans a4,b5.trans a5,b6.trans a6,b7.trans a7,b8.trans a8⟩

private theorem size_tests {m : Mem} {keys : KeyInput m} {s : Cpu} {i : Nat}
    (ready : KeyCursor keys s i) (left : i ≤ keys.old.length) :
    (s.regs.r9 ≤ s.regs.rcx ↔ keys.old.length ≤ i) ∧
      (s.regs.r12 ≤ s.regs.rcx ↔ keys.new.length ≤ i) ∧
      (s.regs.r9 = s.regs.r12 ↔ keys.old.length = keys.new.length) := by
  have lSmall : keys.old.length < 2^64 := by have := keys.oldBound; omega
  have rSmall : keys.new.length < 2^64 := by have := keys.newBound; omega
  have iSmall : i < 2^64 := Nat.lt_of_le_of_lt left lSmall
  have oldEnded : s.regs.r9 ≤ s.regs.rcx ↔ keys.old.length ≤ i := by
    rw [ready.oldSize,ready.cursor,reg_le_size _ _ lSmall iSmall]
  have newEnded : s.regs.r12 ≤ s.regs.rcx ↔ keys.new.length ≤ i := by
    rw [ready.newSize,ready.cursor,reg_le_size _ _ rSmall iSmall]
  have lengths : s.regs.r9 = s.regs.r12 ↔ keys.old.length = keys.new.length := by
    rw [ready.oldSize,ready.newSize,reg_eq_size _ _ lSmall rSmall]
  exact ⟨oldEnded,newEnded,lengths⟩

theorem key_loop {g : Grants} {initial first : Cpu} (entry : Entry g initial)
    (keys : KeyInput first.mem) (remaining : Nat) {s : Cpu} {i : Nat}
    (cursor : Cursor initial.rip 22 s) (ready : KeyCursor keys s i)
    (left : i ≤ keys.old.length) (right : i ≤ keys.new.length)
    (fuel : remaining = min keys.old.length keys.new.length-i) :
    ∃ t, Replay initial.rip (continuation initial) s
        (keyRetirement initial.rip keys.oldBase keys.newBase keys.old keys.new i remaining) t ∧
      t.rip = sitePC initial.rip (keyExit (keyScan (keys.old.drop i) (keys.new.drop i))) ∧
      t.mem = s.mem ∧ t.ms = none ∧ preservedKey s t := by
  induction remaining generalizing s i with
  | zero =>
    obtain ⟨oldEnded,newEnded,lengths⟩ := size_tests ready left
    have firstRun := key_bounds entry cursor
    by_cases old : keys.old.length ≤ i
    · have take := oldEnded.mpr old
      simp only [boundsEvents,boundsAdvance,if_pos take] at firstRun
      let u := (compared s initial.rip 23 .q .rcx .r9).setRip (sitePC initial.rip 33)
      have nextCursor : Cursor initial.rip 33 u := ⟨cursor.loaded,cursor.live,rfl⟩
      have exit := length_exit entry nextCursor
      have oldNil : keys.old.drop i = [] := List.drop_eq_nil_iff.mpr old
      by_cases same : keys.old.length = keys.new.length
      · have newNil : keys.new.drop i = [] := List.drop_eq_nil_iff.mpr (by omega)
        have matched : u.regs.r9 = u.regs.r12 := lengths.mpr same
        simp only [if_pos matched] at exit
        simp only [keyRetirement,if_pos old,oldNil,newNil,keyScan]
        exact ⟨_, firstRun.append exit, rfl,rfl,cursor.live,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
      · have newActive : i < keys.new.length := by omega
        have diff : u.regs.r9 ≠ u.regs.r12 := fun eq => same (lengths.mp eq)
        rw [List.drop_eq_getElem_cons newActive]
        simp only [if_neg diff] at exit
        simp only [keyRetirement,if_pos old,oldNil,keyScan]
        exact ⟨_, firstRun.append exit, rfl,rfl,cursor.live,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
    · have new : keys.new.length ≤ i := by omega
      have cont := fun h => old (oldEnded.mp h)
      have stop := newEnded.mpr new
      simp only [boundsEvents,boundsAdvance,if_neg cont,if_pos stop] at firstRun
      have newNil : keys.new.drop i = [] := List.drop_eq_nil_iff.mpr new
      rw [List.drop_eq_getElem_cons (by omega : i < keys.old.length)]
      simp only [keyRetirement,if_neg old,newNil,keyScan]
      exact ⟨_, firstRun, rfl,rfl,cursor.live,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
  | succ n ih =>
    obtain ⟨oldEnded,newEnded,_⟩ := size_tests ready left
    have iOld : i < keys.old.length := by omega
    have iNew : i < keys.new.length := by omega
    have contOld : ¬s.regs.r9 ≤ s.regs.rcx := fun h => Nat.not_le_of_gt iOld (oldEnded.mp h)
    have contNew : ¬s.regs.r12 ≤ s.regs.rcx := fun h => Nat.not_le_of_gt iNew (newEnded.mp h)
    let u := (compared (compared s initial.rip 23 .q .rcx .r9) initial.rip 25 .q .rcx .r12).setRip (sitePC initial.rip 26)
    have bounds := key_bounds entry cursor
    simp only [boundsEvents,boundsAdvance,if_neg contOld,if_neg contNew] at bounds
    have compared := compare_bytes entry (show Cursor initial.rip 26 u from ⟨cursor.loaded,cursor.live,rfl⟩)
    have addrA : addrLeft u = keys.oldBase+BitVec.ofNat 64 i := by
      change s.regs.r10+s.regs.rcx = _
      rw [ready.oldBase,ready.cursor]
    have addrB : addrRight u = keys.newBase+BitVec.ofNat 64 i := by
      change s.regs.rbp+s.regs.rcx = _
      rw [ready.newBase,ready.cursor]
    have a : leftByte u = keys.old[i].toBitVec := by
      unfold leftByte
      rw [addrA]
      change s.mem.read (keys.oldBase+BitVec.ofNat 64 i) = _
      rw [ready.memory]
      exact keys.oldBytes i iOld
    have b : rightByte u = keys.new[i].toBitVec := by
      unfold rightByte
      rw [addrB]
      change s.mem.read (keys.newBase+BitVec.ofNat 64 i) = _
      rw [ready.memory]
      exact keys.newBytes i iNew
    have lower : leftByte u < rightByte u ↔ keys.old[i] < keys.new[i] := by
      rw [a,b]; exact UInt8.lt_iff_toBitVec_lt.symm
    have upper : rightByte u < leftByte u ↔ keys.new[i] < keys.old[i] := by
      rw [a,b]; exact UInt8.lt_iff_toBitVec_lt.symm
    have intact : preservedKey s (keyBytesAt initial.rip u) := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    rw [drop_compare iOld iNew]
    by_cases lo : leftByte u < rightByte u
    · have lo' := lower.mp lo
      rw [if_pos lo']
      have neq : keys.old[i] ≠ keys.new[i] := fun same => UInt8.lt_irrefl _ (same ▸ lo')
      refine ⟨keyBytesAt initial.rip u, ?_, ?_,rfl,cursor.live,intact⟩
      · simpa only [keyRetirement,keyBytesEvents,addrA,addrB,getElem!_pos keys.old i iOld,
          getElem!_pos keys.new i iNew,if_pos lo,if_pos lo',if_neg neq,List.append_nil,List.append_assoc] using bounds.append compared
      · simp only [keyBytesAt,if_pos lo,Cpu.setRip]
    · rw [if_neg (fun h => lo (lower.mpr h))]
      by_cases hi : rightByte u < leftByte u
      · have hi' := upper.mp hi
        rw [if_pos hi']
        have neq : keys.old[i] ≠ keys.new[i] := fun same => UInt8.lt_irrefl _ (same.symm ▸ hi')
        refine ⟨keyBytesAt initial.rip u, ?_, ?_,rfl,cursor.live,intact⟩
        · simpa only [keyRetirement,keyBytesEvents,addrA,addrB,getElem!_pos keys.old i iOld,
            getElem!_pos keys.new i iNew,if_neg lo,if_neg (fun h => lo (lower.mpr h)),if_neg neq,
            List.append_nil,List.append_assoc] using bounds.append compared
        · simp only [keyBytesAt,if_neg lo,if_pos hi,Cpu.setRip]
      · rw [if_neg (fun h => hi (upper.mpr h))]
        let v := keyBytesAt initial.rip u
        have here : v.rip = sitePC initial.rip 31 := by simp only [v,keyBytesAt,if_neg lo,if_neg hi,Cpu.setRip]
        have vc : Cursor initial.rip 31 v := ⟨cursor.loaded,cursor.live,here⟩
        let w := incremented v .rcx (sitePC initial.rip 32)
        have bump := inc_at (j:=32) entry vc .rcx 3 rfl (by decide)
        have wc : Cursor initial.rip 32 w := ⟨cursor.loaded,cursor.live,rfl⟩
        have back := jump_at (j:=22) entry wc (-31#64) rfl (by decide)
        let z := w.setRip (sitePC initial.rip 22)
        have zc : Cursor initial.rip 22 z := ⟨cursor.loaded,cursor.live,rfl⟩
        have runReady : KeyCursor keys z (i+1) := by
          refine ⟨ready.oldBase,ready.newBase,ready.oldSize,ready.newSize,?_,ready.memory⟩
          change s.regs.rcx + 1#64 = _
          rw [ready.cursor,BitVec.ofNat_add]
        obtain ⟨t,result,pc,mem,live,kept⟩ := ih zc runReady (by omega) (by omega) (by omega)
        refine ⟨t, ?_, pc, mem, live, preserved_trans (s:=s) (u:=z) (t:=t) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ kept⟩
        have eq : keys.old[i] = keys.new[i] := by
          apply UInt8.toNat_inj.mp
          have l : ¬keys.old[i].toNat < keys.new[i].toNat := fun h => lo (lower.mpr (UInt8.lt_iff_toNat_lt.mpr h))
          have r : ¬keys.new[i].toNat < keys.old[i].toNat := fun h => hi (upper.mpr (UInt8.lt_iff_toNat_lt.mpr h))
          omega
        simpa only [keyRetirement,keyBytesEvents,addrA,addrB,getElem!_pos keys.old i iOld,
          getElem!_pos keys.new i iNew,if_neg lo,if_neg (fun h => lo (lower.mpr h)),if_pos eq,List.append_assoc] using
          bounds.append (compared.append (bump.append (back.append result)))

end Discv5.EntrySet.X86_64
