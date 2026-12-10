import Proofs.Discv5SetEndpointX86_64Scalar
import Proofs.Discv5ENRTextDecodeX86_64Step

namespace Discv5.SetEndpoint.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in writeN_outside read_write_word)
open Discv5.ENRTextDecode.X86_64 (word_read_unchanged)
set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

def movePC (s : Cpu) (r : GPR) (value pc : Address) : Cpu :=
  {s with regs := s.regs.set r value, rip := pc}

theorem move_at {g : Grants} {initial s : Cpu} {i j : Site} (entry : Entry g initial)
    (cursor : Cursor initial.rip i s) (dst src : GPR) (len : Nat)
    (op : instructionAt i = ⟨.mov .q (.reg dst) (.reg src),len⟩)
    (edge : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!) :
    Replay g initial.rip (continuation initial) s [marked initial.rip i]
      (movePC s dst (s.regs.get src) (sitePC initial.rip j)) := by
  apply retire_at entry cursor
  · rw [op, step_mov_reg_reg .q dst src cursor.live, cursor.pc, site_add _ i j _ edge]
    simp [movePC, Value.writeView_q, Cpu.getReg]
  · rw [op]
    exact congrArg (fun pc => (⟨pc,len,none,none⟩ : Access)) cursor.pc

theorem image_after_write {base a val : Address} {width : Nat} {m : Mem}
    (image : ImageLoaded base m)
    (apart : ∀ i < Image.x86_64.length, ∀ j < width,
      base + BitVec.ofNat 64 i ≠ a + BitVec.ofNat 64 j) :
    ImageLoaded base (m.writeN a val width) := by
  have same : memoryImage base (m.writeN a val width) = memoryImage base m := by
    unfold memoryImage
    apply List.map_congr_left
    intro i hi
    have bound := List.mem_range.mp hi
    rw [writeN_outside _ _ _ _ _ (apart i bound)]
  exact same.trans image

def saves : List GPR := [.rbx,.rbp,.r12,.r13,.r14,.r15]
def saveAddress (s : Cpu) (i : Nat) := s.regs.rsp - BitVec.ofNat 64 (8*(i+1))
def saveTrace (s : Cpu) (n : Nat) : List Event :=
  (List.range n).map (fun i => .caller ⟨s.rip + BitVec.ofNat 64 offsets[i]!,
    instructions[i]!.len, none, some (saveAddress s i,8)⟩)

theorem sp_saved {g : Grants} {s : Cpu} (entry : Entry g s) {i : Nat} (bound : i < 6)
    {j : Nat} (byte : j < 8) : (stack s).Contains (saveAddress s i + BitVec.ofNat 64 j) := by
  have baseEq : saveAddress s i + BitVec.ofNat 64 j =
      (stack s).base + BitVec.ofNat 64 (160-8*(i+1)+j) := by
    have split : 160 = 8*(i+1)+(160-8*(i+1)) := by omega
    change s.regs.rsp - BitVec.ofNat 64 (8*(i+1)) + BitVec.ofNat 64 j =
      s.regs.rsp - BitVec.ofNat 64 160 + BitVec.ofNat 64 (160-8*(i+1)+j)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    congr 1
    rw [show BitVec.ofNat 64 160 = BitVec.ofNat 64 (8*(i+1)) + BitVec.ofNat 64 (160-8*(i+1)) from by
      rw [← BitVec.ofNat_add, ← split], ← BitVec.sub_sub, BitVec.sub_add_cancel]
  rw [baseEq]
  exact offset_in (entry.readValid (stack s) (by simp [readRegions])) (by change 160-8*(i+1)+j < 160; omega)

theorem no_saved_alias {g : Grants} {s : Cpu} (entry : Entry g s) {i j a b : Nat}
    (hi : i < 6) (hj : j < 6) (ha : a < 8) (hb : b < 8) (distinct : i ≠ j) :
    saveAddress s i + BitVec.ofNat 64 a ≠ saveAddress s j + BitVec.ofNat 64 b := by
  have lower := entry.stackLower
  have upper := entry.stackUpper
  intro same
  have address := congrArg BitVec.toNat same
  simp only [saveAddress, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat] at address
  omega

theorem saved_image {g : Grants} {s : Cpu} (entry : Entry g s) {m : Mem}
    (image : ImageLoaded s.rip m) {i : Nat} (fit : i < 6) (value : Address) :
    ImageLoaded s.rip (m.writeN (saveAddress s i) value 8) := by
  apply image_after_write image
  intro a ha b hb same
  have left := offset_in (entry.textValid (callerCode s) (by simp [codeRegions])) ha
  exact entry.stackApart (callerCode s) (by simp [codeRegions]) _ (sp_saved entry fit hb) (same ▸ left)

theorem save_at {g : Grants} {s u : Cpu} (entry : Entry g s) {i : Nat} (fit : i<6)
    (cursor : Cursor s.rip ⟨i,by omega⟩ u)
    (rsp : u.regs.rsp = s.regs.rsp - BitVec.ofNat 64 (8*i))
    (kept : u.regs.get saves[i]! = s.regs.get saves[i]!) :
    let p := saveAddress s i
    let value := s.regs.get saves[i]!
    let t := { (movePC u .rsp p (sitePC s.rip ⟨i+1,by omega⟩)) with mem := u.mem.writeN p value 8 }
    Replay g s.rip (continuation s) u [.caller ⟨s.rip+BitVec.ofNat 64 offsets[i]!, instructions[i]!.len,none,some (p,8)⟩] t ∧
    Cursor s.rip ⟨i+1,by omega⟩ t := by
  let atSite : Site := ⟨i,by omega⟩
  let next : Site := ⟨i+1,by omega⟩
  let p := saveAddress s i
  let value := s.regs.get saves[i]!
  let t := { (movePC u .rsp p (sitePC s.rip next)) with mem := u.mem.writeN p value 8 }
  have op : instructionAt atSite = ⟨.push .q (.reg saves[i]!), instructions[i]!.len⟩ :=
    (show ∀ k : Fin 6, instructions[k.val]! = ⟨.push .q (.reg saves[k.val]!), instructions[k.val]!.len⟩ from by decide +kernel)
      ⟨i,fit⟩
  have advance : BitVec.ofNat 64 offsets[atSite.val]!+BitVec.ofNat 64 instructions[i]!.len =
      BitVec.ofNat 64 offsets[next.val]! :=
    (show ∀ k : Fin 6, BitVec.ofNat 64 offsets[k.val]!+BitVec.ofNat 64 instructions[k.val]!.len =
      BitVec.ofNat 64 offsets[k.val+1]! from by decide +kernel) ⟨i,fit⟩
  have address : u.regs.rsp - 8#64 = p := by
    rw [rsp]
    unfold p saveAddress
    rw [show 8*(i+1)=8*i+8 by omega, BitVec.ofNat_add, ← BitVec.sub_sub]
  have effect : step (instructionAt atSite) u = t := by
    rw [op, step_push_reg .q saves[i]! cursor.live, cursor.pc, site_add _ atSite next _ advance]
    have mask (x : Address) : x &&& (18446744073709551615 : Address) = x := BitVec.and_allOnes
    simp only [t, movePC, Cpu.getReg, Value.trunc, Size.mask, mask, Size.bytes, Mem.writeSize, Bool.false_eq_true, if_false]
    rw [show u.regs.get .rsp = u.regs.rsp from rfl, address, kept]
  have event : observe u (instructionAt atSite) =
      ⟨s.rip+BitVec.ofNat 64 offsets[i]!,instructions[i]!.len,none,some (p,8)⟩ := by
    rw [op]
    change (⟨u.rip,instructions[i]!.len,none,some (u.regs.rsp-8#64,8)⟩ : Access) = _
    rw [address, cursor.pc]
    rfl
  exact ⟨retire_at entry cursor effect event, saved_image entry cursor.loaded fit value, cursor.live, rfl⟩

structure Saved (s t : Cpu) (n : Nat) : Prop where
  regs : t.regs = s.regs.set .rsp (s.regs.rsp - BitVec.ofNat 64 (8*n))
  words : ∀ i < n, t.mem.readN (saveAddress s i) 8 = s.regs.get saves[i]!
  outside : ∀ a, ¬(stack s).Contains a → t.mem.read a = s.mem.read a
  flags : t.flags = s.flags

theorem save_prefix {g : Grants} {s : Cpu} (entry : Entry g s) (n : Nat) (bound : n ≤ 6) :
    ∃ t, Replay g s.rip (continuation s) s (saveTrace s n) t ∧ Cursor s.rip ⟨n,by omega⟩ t ∧ Saved s t n := by
  induction n with
  | zero =>
    refine ⟨s, .done _, ⟨entry.callerImage, entry.live, ?_⟩, ⟨by simp [Regs.set], ?_, fun _ _ => rfl, rfl⟩⟩
    · simp [sitePC, offsets]
    · intro i hi; omega
  | succ n ih =>
    obtain ⟨u,run,cursor,saved⟩ := ih (by omega)
    have rsp : u.regs.rsp = s.regs.rsp - BitVec.ofNat 64 (8*n) := by rw [saved.regs]; rfl
    have unreserved : .rsp ≠ saves[n]! :=
      (show ∀ k : Fin 6, .rsp ≠ saves[k.val]! from by decide +kernel) ⟨n,by omega⟩
    have reg : u.regs.get saves[n]! = s.regs.get saves[n]! := by
      rw [saved.regs, Regs.get_set_ne _ _ _ _ unreserved]
    obtain ⟨push,next⟩ := save_at entry (i:=n) (by omega) cursor rsp reg
    refine ⟨_, ?_, next, ⟨?_, ?_, ?_, saved.flags⟩⟩
    · rw [saveTrace, List.range_succ, List.map_append]
      exact run.append push
    · change u.regs.set .rsp (saveAddress s n) = _
      rw [saved.regs]
      rfl
    · intro i within
      by_cases last : i = n
      · subst i
        exact read_write_word _ _ _
      · have stable : (u.mem.writeN (saveAddress s n) (s.regs.get saves[n]!) 8).readN (saveAddress s i) 8 =
            u.mem.readN (saveAddress s i) 8 :=
          word_read_unchanged (fun a ha b hb => no_saved_alias entry (by omega : i<6) (by omega : n<6) ha hb last)
        exact stable.trans (saved.words i (by omega))
    · intro a outside
      change (u.mem.writeN (saveAddress s n) (s.regs.get saves[n]!) 8).read a = _
      rw [writeN_outside, saved.outside _ outside]
      intro j hj same
      exact outside (same.symm ▸ sp_saved entry (by omega : n<6) hj)


end Discv5.SetEndpoint.X86_64
