import Proofs.Discv5SessionPutX86_64PublicCopy
namespace Discv5.SessionPut.X86_64
open X86 Discv5.Baseline
open Discv5.SessionPut.ExpectedX86_64
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem key_word_public {base stop : Address} {s : Cpu} {i j k : Site}
    {orig : Cpu} (valid : (outputSlot orig).Valid) (chosen : s.regs.r14 = selectedAddress orig)
    (cursor : Cursor base i s) (away : ∀ site : Site, sitePC base site ≠ stop)
    (src : GPR) (srcOff dstOff : Address) (loadLen storeLen : Nat)
    (offset : dstOff ∈ [64#64, 72#64, 80#64, 88#64, 96#64, 104#64])
    (loadOp : instructionAt i = ⟨.mov .q (.reg .rax) (.mem (relative src srcOff)), loadLen⟩)
    (loadNext : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 loadLen = BitVec.ofNat 64 offsets[j.val]!)
    (storeOp : instructionAt j = ⟨.mov .q (.mem (relative .r14 dstOff)) (.reg .rax), storeLen⟩)
    (storeNext : BitVec.ofNat 64 offsets[j.val]! + BitVec.ofNat 64 storeLen = BitVec.ofNat 64 offsets[k.val]!)
    (apart : ∀ n < Image.x86_64.length, ∀ m < 8,
      base + BitVec.ofNat 64 n ≠ s.regs.r14 + dstOff + BitVec.ofNat 64 m) :
    ∃ t, Replay base stop s
      [⟨sitePC base i, loadLen, some (s.regs.get src + srcOff, 8), none⟩,
       ⟨sitePC base j, storeLen, none, some (s.regs.r14 + dstOff, 8)⟩] t ∧ Cursor base k t ∧
      t.mem = s.mem.writeSize .q (s.regs.r14 + dstOff) (s.mem.readSize .q (s.regs.get src + srcOff)) ∧
      t.regs = s.regs.set .rax (s.mem.readSize .q (s.regs.get src + srcOff)) := by
  let a := afterKeyLoad base j src srcOff s
  have first := load_word_at cursor (by rw [cursor.here]; exact away i) src srcOff loadLen loadOp loadNext
  change Replay base stop s _ a ∧ Cursor base j a at first
  have preserved : ImageLoaded base (a.mem.writeSize .q (a.regs.get .r14 + dstOff) a.regs.rax) := by
    apply image_after_word _ first.2.loaded
    simpa [a, afterKeyLoad, Regs.get, Regs.set] using apart
  have second := store_word_at first.2 (by rw [first.2.here]; exact away j)
    .r14 dstOff storeLen storeOp storeNext preserved
  let t : Cpu := {a with mem := a.mem.writeSize .q (a.regs.get .r14 + dstOff) a.regs.rax, rip := sitePC base k}
  change Replay base stop a _ t ∧ Cursor base k t at second
  refine ⟨t, ?_, second.2, ?_, ?_⟩
  · simpa [a, afterKeyLoad, Regs.get, Regs.set, cursor.here, first.2.here] using first.1.append second.1
  · simp [t, a, afterKeyLoad, Regs.get, Regs.set]
  · simp [t, a, afterKeyLoad, Regs.get, Regs.set]

def fourKeyTrace (base dst key1 key2 : Address) : List Access :=
  [⟨sitePC base (37 : Site), 4, some (key1 + 0#64, 8), none⟩,
   ⟨sitePC base (38 : Site), 4, none, some (dst + 72#64, 8)⟩,
   ⟨sitePC base (39 : Site), 5, some (key1 + 8#64, 8), none⟩,
   ⟨sitePC base (40 : Site), 4, none, some (dst + 80#64, 8)⟩,
   ⟨sitePC base (41 : Site), 4, some (key2 + 0#64, 8), none⟩,
   ⟨sitePC base (42 : Site), 4, none, some (dst + 88#64, 8)⟩,
   ⟨sitePC base (43 : Site), 4, some (key2 + 8#64, 8), none⟩,
   ⟨sitePC base (44 : Site), 4, none, some (dst + 96#64, 8)⟩]

theorem four_key_words_public {base stop : Address} {s : Cpu}
    {orig : Cpu} (valid : (outputSlot orig).Valid) (chosen : s.regs.r14 = selectedAddress orig)
    (cursor : Cursor base (37 : Site) s) (away : ∀ site : Site, sitePC base site ≠ stop)
    (apart : ∀ off ∈ [72#64, 80#64, 88#64, 96#64], ∀ n < Image.x86_64.length, ∀ m < 8,
      base + BitVec.ofNat 64 n ≠ s.regs.r14 + off + BitVec.ofNat 64 m) :
    ∃ (a b c t : Cpu), Replay base stop s (fourKeyTrace base s.regs.r14 s.regs.r12 s.regs.r13) t ∧ Cursor base (45 : Site) t ∧
      a.mem = s.mem.writeSize .q (s.regs.r14 + 72#64) (s.mem.readSize .q (s.regs.r12 + 0#64)) ∧
      b.mem = a.mem.writeSize .q (s.regs.r14 + 80#64) (a.mem.readSize .q (s.regs.r12 + 8#64)) ∧
      c.mem = b.mem.writeSize .q (s.regs.r14 + 88#64) (b.mem.readSize .q (s.regs.r13 + 0#64)) ∧
      t.mem = c.mem.writeSize .q (s.regs.r14 + 96#64) (c.mem.readSize .q (s.regs.r13 + 8#64)) ∧
      t.regs.r14 = s.regs.r14 ∧ t.regs.r12 = s.regs.r12 ∧ t.regs.r13 = s.regs.r13 ∧ LoopKept s t := by
  obtain ⟨a, ra, ca, ma, ga⟩ := key_word_public valid chosen (j := 38) (k := 39) cursor away
    .r12 0 72 4 4 (by simp) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (apart 72 (by simp))
  have ka : LoopKept s a := by simp [LoopKept, ga, Regs.set]
  have ar : a.regs.r14 = s.regs.r14 ∧ a.regs.r12 = s.regs.r12 ∧ a.regs.r13 = s.regs.r13 := by
    simp [ga, Regs.set]
  have apartB : ∀ n < Image.x86_64.length, ∀ m < 8,
      base + BitVec.ofNat 64 n ≠ a.regs.r14 + 80#64 + BitVec.ofNat 64 m := by
    simpa [ar.1] using apart 80 (by simp)
  obtain ⟨b, rb, cb, mb, gb⟩ := key_word_public valid (ar.1.trans chosen) (j := 40) (k := 41) ca away
    .r12 8 80 5 4 (by simp) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) apartB
  have kb : LoopKept a b := by simp [LoopKept, gb, Regs.set]
  have br : b.regs.r14 = s.regs.r14 ∧ b.regs.r12 = s.regs.r12 ∧ b.regs.r13 = s.regs.r13 := by
    simp [gb, Regs.set, ar.1, ar.2.1, ar.2.2]
  have apartC : ∀ n < Image.x86_64.length, ∀ m < 8,
      base + BitVec.ofNat 64 n ≠ b.regs.r14 + 88#64 + BitVec.ofNat 64 m := by
    simpa [br.1] using apart 88 (by simp)
  obtain ⟨c, rc, cc, mc, gc⟩ := key_word_public valid (br.1.trans chosen) (j := 42) (k := 43) cb away
    .r13 0 88 4 4 (by simp) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) apartC
  have kc : LoopKept b c := by simp [LoopKept, gc, Regs.set]
  have cr : c.regs.r14 = s.regs.r14 ∧ c.regs.r12 = s.regs.r12 ∧ c.regs.r13 = s.regs.r13 := by
    simp [gc, Regs.set, br.1, br.2.1, br.2.2]
  have apartD : ∀ n < Image.x86_64.length, ∀ m < 8,
      base + BitVec.ofNat 64 n ≠ c.regs.r14 + 96#64 + BitVec.ofNat 64 m := by
    simpa [cr.1] using apart 96 (by simp)
  obtain ⟨t, rt, ct, mt, gt⟩ := key_word_public valid (cr.1.trans chosen) (j := 44) (k := 45) cc away
    .r13 8 96 4 4 (by simp) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) apartD
  have kt : LoopKept c t := by simp [LoopKept, gt, Regs.set]
  refine ⟨a, b, c, t, ?_, ct, ?_⟩
  · simpa [fourKeyTrace, Regs.get, ar.1, ar.2.1, br.1, br.2.2, cr.1, cr.2.2,
      List.append_assoc] using ((ra.append rb).append rc).append rt
  simp only [Regs.get] at ma mb mc mt
  refine ⟨ma, ?_, ?_, ?_, ?_⟩
  · simpa [ar.1, ar.2.1] using mb
  · simpa [br.1, br.2.2] using mc
  · simpa [cr.1, cr.2.2] using mt
  · exact ⟨by simp [gt, Regs.set, cr.1], by simp [gt, Regs.set, cr.2.1],
      by simp [gt, Regs.set, cr.2.2], ((ka.trans kb).trans kc).trans kt⟩

theorem zero_counter_public {base stop : Address} {s : Cpu}
    {orig : Cpu} (valid : (outputSlot orig).Valid) (chosen : s.regs.r14 = selectedAddress orig)
    (cursor : Cursor base (45 : Site) s) (away : s.rip ≠ stop)
    (apart : ∀ n < Image.x86_64.length, ∀ m < 8,
      base + BitVec.ofNat 64 n ≠ s.regs.r14 + 104#64 + BitVec.ofNat 64 m) :
    ∃ t, Replay base stop s [⟨sitePC base (45 : Site), 8, none, some (s.regs.r14 + 104#64, 8)⟩] t ∧ Cursor base (46 : Site) t ∧
      t.mem = s.mem.writeSize .q (s.regs.r14 + 104#64) 0 ∧ t.regs = s.regs := by
  let t : Cpu := {s with
    mem := s.mem.writeSize .q (s.regs.r14 + 104#64) 0
    rip := sitePC base (46 : Site)}
  have effect : step ⟨.mov .q (.mem (relative .r14 104)) (.imm 0), 8⟩ s = t := by
    simp [step, cursor.live, Cpu.stopped, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, relative, Ea.addr, Ea.offset, Regs.get,
      Value.trunc_q, cursor.here, t, sitePC, offsets, BitVec.add_assoc]
    rfl
  have op : instructionAt (45 : Site) = ⟨.mov .q (.mem (relative .r14 104)) (.imm 0), 8⟩ := by decide +kernel
  have fetched := fetch_site base s 45 cursor.loaded cursor.here
  rw [op] at fetched
  have run : Replay base stop s [observe s ⟨.mov .q (.mem (relative .r14 104)) (.imm 0), 8⟩] t := by
    rw [← effect]
    exact .next cursor.live away fetched (.done _)
  have image := image_after_word 0 cursor.loaded apart
  refine ⟨t, ?_, ⟨rfl, cursor.live, image⟩, rfl, rfl⟩
  simpa [observe, relative, Ea.addr, Ea.offset, Regs.get, cursor.here] using run

theorem write_marker_public {base stop : Address} {s : Cpu}
    {orig : Cpu} (valid : (outputSlot orig).Valid) (chosen : s.regs.r14 = selectedAddress orig)
    (cursor : Cursor base (46 : Site) s) (away : ∀ site : Site, sitePC base site ≠ stop)
    (apart : ∀ n < Image.x86_64.length, ∀ m < 8,
      base + BitVec.ofNat 64 n ≠ s.regs.r14 + 64#64 + BitVec.ofNat 64 m) :
    ∃ t, Replay base stop s
      [⟨sitePC base (46 : Site), 4, some (s.regs.r15 + 24#64, 8), none⟩,
       ⟨sitePC base (47 : Site), 4, none, none⟩,
       ⟨sitePC base (48 : Site), 4, none, none⟩,
       ⟨sitePC base (49 : Site), 4, none, some (s.regs.r14 + 64#64, 8)⟩] t ∧ Cursor base (50 : Site) t ∧
      t.mem = s.mem.writeSize .q (s.regs.r14 + 64#64)
        (Discv5.SessionPut.saturatedMarker (s.mem.readSize .q (s.regs.r15 + 24#64))) ∧
      t.regs.r14 = s.regs.r14 ∧ LoopKept s t := by
  let a : Cpu := {s with
    regs := s.regs.set .rax (s.mem.readSize .q (s.regs.r15 + 24#64))
    rip := sitePC base (47 : Site)}
  have first := load_word_at (j := 47) cursor (by rw [cursor.here]; exact away 46)
    .r15 24 4 (by decide +kernel) (by decide +kernel)
  change Replay base stop s _ a ∧ Cursor base 47 a at first
  let mid := step ⟨.bin .add .q (.reg .rax) (.imm 1), 4⟩ a
  let b := step ⟨.bin .sbb .q (.reg .rax) (.imm 0), 4⟩ mid
  have arith := marker_replay first.2.loaded first.2.live first.2.here
    (by rw [first.2.here]; exact away 47)
    (by rw [first.2.here]; simp only [sitePC, offsets, BitVec.add_assoc]; exact away 48)
  change Replay base stop a _ b ∧ b.regs.rax = Discv5.SessionPut.saturatedMarker a.regs.rax at arith
  have midEffect := Discv5.Bucket.X86_64.immediate_add a .rax 1 4 first.2.live
  have midLive : mid.ms = none := by simpa [mid, midEffect, Cpu.setRip, Cpu.setReg, Cpu.setFlags] using first.2.live
  have bEffect := step_sbb_reg_op (len := 4) .q .rax false (.imm 0) midLive (by decide)
  have facts : b.rip = sitePC base (49 : Site) ∧ b.mem = s.mem ∧ b.ms = none ∧
      b.regs.r14 = s.regs.r14 := by
    simp [b, bEffect, mid, midEffect, a, Cpu.setRip, Cpu.setReg, Cpu.setFlags, Cpu.getReg,
      Cpu.readOperand, Regs.get, Regs.set, Value.writeView_q, first.2.here,
      sitePC, offsets, BitVec.add_assoc, cursor.live]
    rfl
  have keepb : LoopKept s b := by
    simp [LoopKept, b, bEffect, mid, midEffect, a, Cpu.setRip, Cpu.setReg, Cpu.setFlags,
      Cpu.getReg, Cpu.readOperand, Regs.get, Regs.set, Value.writeView_q]
  have cb : Cursor base (49 : Site) b :=
    ⟨facts.1, facts.2.2.1, by simpa [facts.2.1] using cursor.loaded⟩
  have image : ImageLoaded base (b.mem.writeSize .q (b.regs.get .r14 + 64#64) b.regs.rax) := by
    apply image_after_word _ cb.loaded
    simpa [Regs.get, facts.2.2.2] using apart
  have last := store_word_at (j := 50) cb (by rw [cb.here]; exact away 49)
    .r14 64 4 (by decide +kernel) (by decide +kernel) image
  let t : Cpu := {b with
    mem := b.mem.writeSize .q (b.regs.get .r14 + 64#64) b.regs.rax
    rip := sitePC base (50 : Site)}
  change Replay base stop b _ t ∧ Cursor base 50 t at last
  have midPc : mid.rip = sitePC base (48 : Site) := by
    simp [mid, midEffect, a, Cpu.setRip, Cpu.setReg, Cpu.setFlags, first.2.here,
      sitePC, offsets, BitVec.add_assoc]
    rfl
  refine ⟨t, ?_, last.2, ?_, ?_, ?_⟩
  · have path := (first.1.append arith.1).append last.1
    simp only [observe] at path
    change (step ⟨.bin .add .q (.reg .rax) (.imm 1), 4⟩ a).rip = sitePC base (48 : Site) at midPc
    rw [midPc] at path
    simpa only [observe, Regs.get, cursor.here, first.2.here, facts.1,
      facts.2.2.2, List.singleton_append] using path
  · simp [t, Regs.get, facts.2.1, facts.2.2.2, arith.2, a, Regs.set]
  · simpa [t] using facts.2.2.2
  · simpa [t, LoopKept] using keepb

def tailPublicTrace (base dst key1 key2 context : Address) : List Access :=
  fourKeyTrace base dst key1 key2 ++
   [⟨sitePC base (45 : Site), 8, none, some (dst + 104#64, 8)⟩,
    ⟨sitePC base (46 : Site), 4, some (context + 24#64, 8), none⟩,
    ⟨sitePC base (47 : Site), 4, none, none⟩,
    ⟨sitePC base (48 : Site), 4, none, none⟩,
    ⟨sitePC base (49 : Site), 4, none, some (dst + 64#64, 8)⟩]

theorem write_tail_public {base stop : Address} {s : Cpu}
    {orig : Cpu} (valid : (outputSlot orig).Valid) (chosen : s.regs.r14 = selectedAddress orig)
    (cursor : Cursor base (37 : Site) s) (away : ∀ site : Site, sitePC base site ≠ stop)
    (apart : ∀ off ∈ [64#64, 72#64, 80#64, 88#64, 96#64, 104#64],
      ∀ n < Image.x86_64.length, ∀ m < 8,
      base + BitVec.ofNat 64 n ≠ s.regs.r14 + off + BitVec.ofNat 64 m) :
    ∃ (a b c d z t : Cpu), Replay base stop s (tailPublicTrace base s.regs.r14 s.regs.r12 s.regs.r13 s.regs.r15) t ∧ Cursor base (50 : Site) t ∧
      a.mem = s.mem.writeSize .q (s.regs.r14 + 72#64) (s.mem.readSize .q (s.regs.r12 + 0#64)) ∧
      b.mem = a.mem.writeSize .q (s.regs.r14 + 80#64) (a.mem.readSize .q (s.regs.r12 + 8#64)) ∧
      c.mem = b.mem.writeSize .q (s.regs.r14 + 88#64) (b.mem.readSize .q (s.regs.r13 + 0#64)) ∧
      d.mem = c.mem.writeSize .q (s.regs.r14 + 96#64) (c.mem.readSize .q (s.regs.r13 + 8#64)) ∧
      z.mem = d.mem.writeSize .q (s.regs.r14 + 104#64) 0 ∧
      t.mem = z.mem.writeSize .q (s.regs.r14 + 64#64)
        (Discv5.SessionPut.saturatedMarker (z.mem.readSize .q (s.regs.r15 + 24#64))) ∧
      t.regs.r14 = s.regs.r14 ∧ LoopKept s t := by
  have keysApart : ∀ off ∈ [72#64, 80#64, 88#64, 96#64], ∀ n < Image.x86_64.length, ∀ m < 8,
      base + BitVec.ofNat 64 n ≠ s.regs.r14 + off + BitVec.ofNat 64 m := by
    intro off member
    apply apart off
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member ⊢
    rcases member with rfl | rfl | rfl | rfl <;> simp
  obtain ⟨a, b, c, d, keys, cd, ma, mb, mc, md, dr, d12, d13, dk⟩ :=
    four_key_words_public valid chosen cursor away keysApart
  have counterApart : ∀ n < Image.x86_64.length, ∀ m < 8,
      base + BitVec.ofNat 64 n ≠ d.regs.r14 + 104#64 + BitVec.ofNat 64 m := by
    simpa [dr] using apart 104 (by simp)
  obtain ⟨z, counter, cz, mz, gz⟩ := zero_counter_public valid (dr.trans chosen) cd (by rw [cd.here]; exact away 45) counterApart
  have zr : z.regs.r14 = s.regs.r14 := by simp [gz, dr]
  have zk : LoopKept d z := by simp [LoopKept, gz]
  have markerApart : ∀ n < Image.x86_64.length, ∀ m < 8,
      base + BitVec.ofNat 64 n ≠ z.regs.r14 + 64#64 + BitVec.ofNat 64 m := by
    simpa [zr] using apart 64 (by simp)
  obtain ⟨t, marker, ct, mt, tr, tk⟩ := write_marker_public valid (zr.trans chosen) cz away markerApart
  refine ⟨a, b, c, d, z, t, ?_, ct, ma, mb, mc, md, ?_, ?_, tr.trans zr, (dk.trans zk).trans tk⟩
  · have r15 : z.regs.r15 = s.regs.r15 := by
      calc
        z.regs.r15 = d.regs.r15 := congrArg (fun r : Regs => r.r15) gz
        _ = s.regs.r15 := dk.2.2.2.2.1
    simpa [tailPublicTrace, dr, zr, r15, List.append_assoc] using (keys.append counter).append marker
  · simpa [dr] using mz
  · have r15 : z.regs.r15 = s.regs.r15 := by
      calc
        z.regs.r15 = d.regs.r15 := congrArg (fun r : Regs => r.r15) gz
        _ = s.regs.r15 := dk.2.2.2.2.1
    rw [mt, zr, r15]


def restorePublicTrace (base stack : Address) : List Access :=
  [⟨sitePC base (52 : Site), 2, some (stack, 8), none⟩,
   ⟨sitePC base (53 : Site), 2, some (stack + 8#64, 8), none⟩,
   ⟨sitePC base (54 : Site), 2, some (stack + 16#64, 8), none⟩,
   ⟨sitePC base (55 : Site), 2, some (stack + 24#64, 8), none⟩,
   ⟨sitePC base (56 : Site), 1, some (stack + 32#64, 8), none⟩,
   ⟨sitePC base (57 : Site), 1, some (stack + 40#64, 8), none⟩]

theorem return_prepare_public {base stop : Address} {s : Cpu}
    (cursor : Cursor base (50 : Site) s) (away : ∀ site : Site, sitePC base site ≠ stop) :
    ∃ t, Replay base stop s [⟨sitePC base (50 : Site), 3, none, none⟩, ⟨sitePC base (51 : Site), 4, none, none⟩] t ∧ Cursor base (52 : Site) t ∧
      t = returnReady base s ∧ t.regs.rax = s.regs.r14 ∧ t.regs.rsp = s.regs.rsp + 8#64 ∧
      t.mem = s.mem := by
  let a : Cpu := {s with regs := s.regs.set .rax s.regs.r14, rip := sitePC base (51 : Site)}
  let b := returnReady base s
  have first := move_at (j := 51) cursor (by rw [cursor.here]; exact away 50)
    .rax .r14 3 (by decide +kernel) (by decide +kernel)
  change Replay base stop s _ a ∧ Cursor base 51 a at first
  have effect : step ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩ a = b := by
    rw [Discv5.Bucket.X86_64.immediate_add a .rsp 8 4 first.2.live, first.2.here]
    simp [b, returnReady, a, Cpu.setFlags, Cpu.setReg, Cpu.setRip, Regs.get, Regs.set,
      Value.writeView_q, sitePC, offsets, BitVec.add_assoc]
    rfl
  have op : instructionAt (51 : Site) = ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩ := by decide +kernel
  have fetched := fetch_site base a 51 first.2.loaded first.2.here
  rw [op] at fetched
  have last : Replay base stop a [observe a ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩] b := by
    rw [← effect]
    exact .next first.2.live (by rw [first.2.here]; exact away 51) fetched (.done _)
  refine ⟨b, ?_, ?_, rfl, ?_⟩
  · simpa [observe, cursor.here, first.2.here] using first.1.append last
  · exact ⟨rfl, by simpa [b, returnReady, a] using cursor.live,
      by simpa [b, returnReady, a] using cursor.loaded⟩
  · simp [b, returnReady, a, Regs.set, observe]

theorem restore_six_public {base stop : Address} {s : Cpu}
    (cursor : Cursor base (52 : Site) s) (away : ∀ site : Site, sitePC base site ≠ stop) :
    ∃ t, Replay base stop s (restorePublicTrace base s.regs.rsp) t ∧ Cursor base (58 : Site) t ∧
      t.regs.rax = s.regs.rax ∧ t.regs.rsp = s.regs.rsp + 48#64 ∧ t.mem = s.mem ∧
      t.regs.r15 = s.mem.readSize .q s.regs.rsp ∧
      t.regs.r14 = s.mem.readSize .q (s.regs.rsp + 8#64) ∧
      t.regs.r13 = s.mem.readSize .q (s.regs.rsp + 16#64) ∧
      t.regs.r12 = s.mem.readSize .q (s.regs.rsp + 24#64) ∧
      t.regs.rbp = s.mem.readSize .q (s.regs.rsp + 32#64) ∧
      t.regs.rbx = s.mem.readSize .q (s.regs.rsp + 40#64) := by
  let t1 := popState base 53 .r15 s
  have h1 := pop_at (j := 53) cursor (by rw [cursor.here]; exact away 52)
    .r15 2 (by decide +kernel) (by decide +kernel)
  change Replay base stop s _ t1 ∧ Cursor base 53 t1 at h1
  let t2 := popState base 54 .r14 t1
  have h2 := pop_at (j := 54) h1.2 (by rw [h1.2.here]; exact away 53)
    .r14 2 (by decide +kernel) (by decide +kernel)
  change Replay base stop t1 _ t2 ∧ Cursor base 54 t2 at h2
  let t3 := popState base 55 .r13 t2
  have h3 := pop_at (j := 55) h2.2 (by rw [h2.2.here]; exact away 54)
    .r13 2 (by decide +kernel) (by decide +kernel)
  change Replay base stop t2 _ t3 ∧ Cursor base 55 t3 at h3
  let t4 := popState base 56 .r12 t3
  have h4 := pop_at (j := 56) h3.2 (by rw [h3.2.here]; exact away 55)
    .r12 2 (by decide +kernel) (by decide +kernel)
  change Replay base stop t3 _ t4 ∧ Cursor base 56 t4 at h4
  let t5 := popState base 57 .rbp t4
  have h5 := pop_at (j := 57) h4.2 (by rw [h4.2.here]; exact away 56)
    .rbp 1 (by decide +kernel) (by decide +kernel)
  change Replay base stop t4 _ t5 ∧ Cursor base 57 t5 at h5
  let t6 := popState base 58 .rbx t5
  have h6 := pop_at (j := 58) h5.2 (by rw [h5.2.here]; exact away 57)
    .rbx 1 (by decide +kernel) (by decide +kernel)
  change Replay base stop t5 _ t6 ∧ Cursor base 58 t6 at h6
  refine ⟨t6, ?_, h6.2, ?_⟩
  · simpa [restorePublicTrace, t1, t2, t3, t4, t5, popState, Regs.set, BitVec.add_assoc,
      cursor.here, h1.2.here, h2.2.here, h3.2.here, h4.2.here, h5.2.here] using
      (((((h1.1.append h2.1).append h3.1).append h4.1).append h5.1).append h6.1)
  simp [t6, t5, t4, t3, t2, t1, popState, Regs.set, BitVec.add_assoc]


theorem return_at_public {base stop : Address} {s : Cpu}
    (cursor : Cursor base (58 : Site) s) (away : s.rip ≠ stop)
    (canonicalReturn : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    ∃ t, Replay base stop s [⟨sitePC base (58 : Site), 1, some (s.regs.rsp, 8), none⟩] t ∧
      t.rip = s.mem.readSize .q s.regs.rsp ∧ t.regs.rsp = s.regs.rsp + 8#64 ∧
      t.regs.rax = s.regs.rax ∧ t.mem = s.mem ∧ t.ms = none ∧
      t.regs = s.regs.set .rsp (s.regs.rsp + 8#64) := by
  let t : Cpu := {s with
    regs := s.regs.set .rsp (s.regs.rsp + 8#64)
    rip := s.mem.readSize .q s.regs.rsp}
  have effect : step ⟨.ret, 1⟩ s = t := by
    have h := Discv5.Bucket.X86_64.return_effect s cursor.live canonicalReturn
    simpa [Discv5.Bucket.X86_64.continuation, Cpu.setReg, Cpu.setRip, Value.writeView_q, t] using h
  have op : instructionAt (58 : Site) = ⟨.ret, 1⟩ := by decide +kernel
  have fetched := fetch_site base s 58 cursor.loaded cursor.here
  rw [op] at fetched
  have run : Replay base stop s [observe s ⟨.ret, 1⟩] t := by
    rw [← effect]
    exact .next cursor.live away fetched (.done _)
  refine ⟨t, ?_, ?_⟩
  · simpa [observe, cursor.here] using run
  simp [t, Regs.set, cursor.live, observe]


def exitPublicTrace (base stack : Address) : List Access :=
  [⟨sitePC base (50 : Site), 3, none, none⟩,
   ⟨sitePC base (51 : Site), 4, none, none⟩] ++
  restorePublicTrace base (stack + 8#64) ++
  [⟨sitePC base (58 : Site), 1, some (stack + 56#64, 8), none⟩]

theorem exit_run_public {base stop : Address} {s : Cpu}
    (cursor : Cursor base (50 : Site) s) (away : ∀ site : Site, sitePC base site ≠ stop)
    (canonicalReturn : canonical (s.mem.readSize .q (s.regs.rsp + 56#64)) = true) :
    ∃ t, Replay base stop s (exitPublicTrace base s.regs.rsp) t ∧
      t.rip = s.mem.readSize .q (s.regs.rsp + 56#64) ∧
      t.regs.rsp = s.regs.rsp + 64#64 ∧ t.regs.rax = s.regs.r14 ∧ t.mem = s.mem ∧
      t.regs.r15 = s.mem.readSize .q (s.regs.rsp + 8#64) ∧
      t.regs.r14 = s.mem.readSize .q (s.regs.rsp + 16#64) ∧
      t.regs.r13 = s.mem.readSize .q (s.regs.rsp + 24#64) ∧
      t.regs.r12 = s.mem.readSize .q (s.regs.rsp + 32#64) ∧
      t.regs.rbp = s.mem.readSize .q (s.regs.rsp + 40#64) ∧
      t.regs.rbx = s.mem.readSize .q (s.regs.rsp + 48#64) ∧ t.ms = none := by
  obtain ⟨a, ra, ca, _, ar, asp, am⟩ := return_prepare_public cursor away
  obtain ⟨b, rb, cb, br, bsp, bm, b15, b14, b13, b12, bp, bb⟩ := restore_six_public ca away
  have retValue : b.mem.readSize .q b.regs.rsp = s.mem.readSize .q (s.regs.rsp + 56#64) := by
    simp [bm, am, bsp, asp, BitVec.add_assoc]
  obtain ⟨t, rt, pc, sp, rax, mem, live, regs⟩ :=
    return_at_public cb (by rw [cb.here]; exact away 58) (by simpa [retValue] using canonicalReturn)
  refine ⟨t, ?_, ?_⟩
  · simpa [exitPublicTrace, asp, bsp, BitVec.add_assoc, List.append_assoc] using (ra.append rb).append rt
  rw [regs] at rax
  simp [pc, retValue, sp, bsp, asp, rax, br, ar, mem, bm, am, regs, Regs.set,
    b15, b14, b13, b12, bp, bb, BitVec.add_assoc, live]

theorem tail_exit_public {base stop : Address} {s : Cpu}
    {orig : Cpu} (valid : (Discv5.SessionPut.ExpectedX86_64.outputSlot orig).Valid)
    (chosen : s.regs.r14 = Discv5.SessionPut.ExpectedX86_64.selectedAddress orig)
    (cursor : Cursor base (37 : Site) s) (away : ∀ site : Site, sitePC base site ≠ stop)
    (codeApart : ∀ off ∈ [64#64, 72#64, 80#64, 88#64, 96#64, 104#64],
      ∀ n < Image.x86_64.length, ∀ m < 8,
      base + BitVec.ofNat 64 n ≠ s.regs.r14 + off + BitVec.ofNat 64 m)
    (stackApart : ∀ k < 64, ∀ off ∈ [64#64, 72#64, 80#64, 88#64, 96#64, 104#64], ∀ j < 8,
      s.regs.rsp + BitVec.ofNat 64 k ≠ s.regs.r14 + off + BitVec.ofNat 64 j)
    (canonicalReturn : canonical (s.mem.readSize .q (s.regs.rsp + 56#64)) = true) :
    ∃ t, Replay base stop s (tailPublicTrace base s.regs.r14 s.regs.r12 s.regs.r13 s.regs.r15 ++ exitPublicTrace base s.regs.rsp) t ∧
      t.rip = s.mem.readSize .q (s.regs.rsp + 56#64) ∧
      t.regs.rsp = s.regs.rsp + 64#64 ∧ t.regs.rax = s.regs.r14 ∧
      t.regs.r15 = s.mem.readSize .q (s.regs.rsp + 8#64) ∧
      t.regs.r14 = s.mem.readSize .q (s.regs.rsp + 16#64) ∧
      t.regs.r13 = s.mem.readSize .q (s.regs.rsp + 24#64) ∧
      t.regs.r12 = s.mem.readSize .q (s.regs.rsp + 32#64) ∧
      t.regs.rbp = s.mem.readSize .q (s.regs.rsp + 40#64) ∧
      t.regs.rbx = s.mem.readSize .q (s.regs.rsp + 48#64) ∧ t.ms = none ∧
      (∀ q, (∀ off ∈ [64#64, 72#64, 80#64, 88#64, 96#64, 104#64], ∀ j < 8,
        q ≠ s.regs.r14 + off + BitVec.ofNat 64 j) → t.mem.read q = s.mem.read q) := by
  obtain ⟨a, b, c, d, z, w, run, cw, ma, mb, mc, md, mz, mw, r14, kept⟩ :=
    write_tail_public valid chosen cursor away codeApart
  have frame : ∀ q, (∀ off ∈ [64#64, 72#64, 80#64, 88#64, 96#64, 104#64], ∀ j < 8,
      q ≠ s.regs.r14 + off + BitVec.ofNat 64 j) → w.mem.read q = s.mem.read q :=
    fun q apart => tail_frame ma mb mc md mz mw q apart
  have word (k : Nat) (bound : k + 8 ≤ 64) :
      w.mem.readSize .q (s.regs.rsp + BitVec.ofNat 64 k) =
        s.mem.readSize .q (s.regs.rsp + BitVec.ofNat 64 k) := by
    unfold Mem.readSize
    apply Discv5.IPLAN.X86_64.readN_eq
    intro i hi
    apply frame
    intro off ho j hj
    have hi' : i < 8 := by simpa using hi
    have a := stackApart (k + i) (by omega) off ho j hj
    simpa [BitVec.ofNat_add, BitVec.add_assoc] using a
  have sp : w.regs.rsp = s.regs.rsp := kept.2.2.2.2.2
  have retCan : canonical (w.mem.readSize .q (w.regs.rsp + 56#64)) = true := by
    rw [sp, word 56 (by omega)]
    exact canonicalReturn
  obtain ⟨t, exit, pc, tsp, value, mem, t15, t14, t13, t12, tbp, tbx, live⟩ :=
    exit_run_public cw away retCan
  rw [sp] at exit
  refine ⟨t, run.append exit, ?_⟩
  have frame' : ∀ q, (∀ off ∈ [64#64, 72#64, 80#64, 88#64, 96#64, 104#64], ∀ j < 8,
      q ≠ s.regs.r14 + off + BitVec.ofNat 64 j) → t.mem.read q = s.mem.read q := by
    intro q apart
    rw [mem]
    exact frame q apart
  refine ⟨?_, ?_, value.trans r14, ?_, ?_, ?_, ?_, ?_, ?_, live, frame'⟩
  · simpa [sp, word 56 (by omega)] using pc
  · simpa [sp] using tsp
  · simpa [sp, word 8 (by omega)] using t15
  · simpa [sp, word 16 (by omega)] using t14
  · simpa [sp, word 24 (by omega)] using t13
  · simpa [sp, word 32 (by omega)] using t12
  · simpa [sp, word 40 (by omega)] using tbp
  · simpa [sp, word 48 (by omega)] using tbx


theorem tail_after_copies_public {authority : Discv5.SessionFind.X86_64.Authority}
    {g1 g2 : Discv5.Copy.X86_64.Grants} {stop : Address} {s v a w : Cpu}
    (p : TerminationPolicy authority g1 g2 stop s)
    (cv : Cursor s.rip (37 : Site) w)
    (v14 : v.regs.r14 = selectedAddress s) (a14 : a.regs.r14 = selectedAddress s)
    (selected : w.regs.r14 = selectedAddress s)
    (vsp : v.regs.rsp = (findInput s).regs.rsp + 8#64) (sp : w.regs.rsp = v.regs.rsp)
    (frame : ∀ q, ¬(Discv5.SessionFind.X86_64.stack (findInput s)).Contains q →
        (∀ j < 8, q ≠ (findInput s).regs.rsp + BitVec.ofNat 64 j) →
        ¬(Discv5.Copy.X86_64.destination (firstCopyInput s.rip v)).Contains q →
        ¬(Discv5.Copy.X86_64.destination (secondCopyInput s.rip a)).Contains q →
        w.mem.read q = (findInput s).mem.read q) :
    ∃ t, Replay s.rip stop w (tailPublicTrace s.rip w.regs.r14 w.regs.r12 w.regs.r13 w.regs.r15 ++ exitPublicTrace s.rip w.regs.rsp) t ∧
      t.rip = stop := by
  have dest1 : Discv5.Copy.X86_64.destination (firstCopyInput s.rip v) = firstSlot s := by
    simp [Discv5.Copy.X86_64.destination, firstCopyInput, firstCopyReady, firstSlot, Regs.set, v14]
  have dest2 : Discv5.Copy.X86_64.destination (secondCopyInput s.rip a) = secondSlot s := by
    simp [Discv5.Copy.X86_64.destination, secondCopyInput, secondCopyReady, secondSlot, Regs.set, a14]
  have reads (k : Nat) (bound : k + 8 ≤ 64) :
      w.mem.readSize .q (tailSP s + BitVec.ofNat 64 k) =
        (findInput s).mem.readSize .q (tailSP s + BitVec.ofNat 64 k) := by
    unfold Mem.readSize
    apply Discv5.IPLAN.X86_64.readN_eq
    intro i hi
    have hi8 : i < 8 := by simpa using hi
    have inside : k + i < 64 := by omega
    have stack := p.stackLoan (k + i) inside
    have call := p.stackCall (k + i) inside
    have first := p.stackFirst (k + i) inside
    have second := p.stackSecond (k + i) inside
    apply frame
    · simpa [BitVec.ofNat_add, BitVec.add_assoc] using stack
    · simpa [BitVec.ofNat_add, BitVec.add_assoc] using call
    · simpa [dest1, BitVec.ofNat_add, BitVec.add_assoc] using first
    · simpa [dest2, BitVec.ofNat_add, BitVec.add_assoc] using second
  have stackEq : w.regs.rsp = tailSP s := by simpa [tailSP] using sp.trans vsp
  have tailCode : ∀ off ∈ [64#64, 72#64, 80#64, 88#64, 96#64, 104#64],
      ∀ n < Image.x86_64.length, ∀ m < 8,
      s.rip + BitVec.ofNat 64 n ≠ w.regs.r14 + off + BitVec.ofNat 64 m := by
    simpa [selected] using p.tailCode
  have tailStack : ∀ k < 64, ∀ off ∈ [64#64, 72#64, 80#64, 88#64, 96#64, 104#64], ∀ j < 8,
      w.regs.rsp + BitVec.ofNat 64 k ≠ w.regs.r14 + off + BitVec.ofNat 64 j := by
    simpa [stackEq, selected] using p.tailStack
  have retCan : canonical (w.mem.readSize .q (w.regs.rsp + 56#64)) = true := by
    rw [stackEq, reads 56 (by omega)]
    exact p.returnCanonical
  obtain ⟨t, run, pc, finalSP, result, r15, r14, r13, r12, rbp, rbx, live, tailFrame⟩ :=
    tail_exit_public (selected_address_bounds s p.stage.tableNonzero p.stage.tableValid).2 selected cv p.stage.code.away tailCode tailStack retCan
  exact ⟨t, run, by simpa [stackEq, reads 56 (by omega), p.returnStop] using pc⟩

theorem paired_complete_trace_public
    {aa ab : Discv5.SessionFind.X86_64.Authority}
    {a1 a2 b1 b2 : Discv5.Copy.X86_64.Grants} {sa sb : Address} {a b : Cpu}
    (pa : TerminationPolicy aa a1 a2 sa a) (pb : TerminationPolicy ab b1 b2 sb b)
    (lowA : 128 ≤ a.regs.rsp.toNat) (lowB : 128 ≤ b.regs.rsp.toNat)
    (pub : PublicInputs a b) :
    ∃ ta tb events, Replay a.rip sa a events ta ∧ Replay b.rip sb b events tb ∧
      ta.rip = sa ∧ tb.rip = sb := by
  obtain ⟨ua, ub, va, vb, childA, childB, before, runA, runB, doneA, doneB,
    frameA, frameB, abiA, abiB, cursorA, cursorB, chosenA, chosenB, memA, memB, keptA, keptB, dfA, dfB⟩ :=
      paired_selection_public pa.stage pb.stage lowA lowB pub
  obtain ⟨xa, xb, wa, wb, middle, copyA, copyB, atA, atB, selA, selB, spA, spB,
      r12A, r12B, r13A, r13B, r15A, r15B, x14A, x14B, stableA, stableB⟩ :=
    paired_copy_public pa.stage pb.stage pub frameA frameB abiA abiB cursorA cursorB
      chosenA chosenB memA memB keptA keptB dfA dfB
  have vspA : va.regs.rsp = (findInput a).regs.rsp + 8#64 := keptA.2.2.2.2.2.trans abiA.2.1
  have vspB : vb.regs.rsp = (findInput b).regs.rsp + 8#64 := keptB.2.2.2.2.2.trans abiB.2.1
  obtain ⟨ta, tailA, finalA⟩ := tail_after_copies_public pa atA chosenA x14A selA vspA spA stableA
  obtain ⟨tb, tailB, finalB⟩ := tail_after_copies_public pb atB chosenB x14B selB vspB spB stableB
  have stackSame : wa.regs.rsp = wb.regs.rsp := by
    rw [spA, spB, vspA, vspB, (find_input_registers a).1, (find_input_registers b).1, pub.sp]
  have selectedSame : wa.regs.r14 = wb.regs.r14 :=
    selA.trans ((public_selected_address a b pub).trans selB.symm)
  have key1 : wa.regs.r12 = wb.regs.r12 := r12A.trans (pub.writeKey.trans r12B.symm)
  have key2 : wa.regs.r13 = wb.regs.r13 := r13A.trans (pub.readKey.trans r13B.symm)
  have ctx : wa.regs.r15 = wb.regs.r15 := r15A.trans (pub.scratch.trans r15B.symm)
  refine ⟨ta, tb, (before ++ middle) ++ (tailPublicTrace a.rip wa.regs.r14 wa.regs.r12 wa.regs.r13 wa.regs.r15 ++ exitPublicTrace a.rip wa.regs.rsp),
    (runA.append copyA).append tailA, ?_, finalA, finalB⟩
  rw [pub.pc, selectedSame, key1, key2, ctx, stackSame]
  exact (runB.append copyB).append tailB

theorem paired_prefix_trace_public
    {aa ab : Discv5.SessionFind.X86_64.Authority}
    {a1 a2 b1 b2 : Discv5.Copy.X86_64.Grants} {sa sb : Address} {a b : Cpu}
    (pa : PayloadPolicy aa a1 a2 sa a) (pb : PayloadPolicy ab b1 b2 sb b)
    (sourceA : CopySources a) (sourceB : CopySources b)
    (clockA : ClockSource a) (clockB : ClockSource b) (keysA : KeySources a) (keysB : KeySources b)
    (regionsA : FrameRegions a) (regionsB : FrameRegions b)
    (lowA : 128 ≤ a.regs.rsp.toNat) (lowB : 128 ≤ b.regs.rsp.toNat)
    (upA : a.regs.rsp.toNat + 8 ≤ 2^64) (upB : b.regs.rsp.toNat + 8 ≤ 2^64)
    (imagesA : Images a.rip a) (imagesB : Images b.rip b)
    (sepA : ImagesSeparate a) (sepB : ImagesSeparate b)
    (clearA : a.flags.df = false) (clearB : b.flags.df = false)
    (pub : PublicInputs a b) :
    ∀ ua ub traceA traceB, Replay a.rip sa a traceA ua → Replay b.rip sb b traceB ub →
      traceA.length = traceB.length → traceA = traceB := by
  obtain ⟨ta, tb, events, runA, runB, pcA, pcB⟩ := paired_complete_trace_public pa.termination pb.termination lowA lowB pub
  obtain ⟨fa, ea, ra, pca, _, _, _, _, progressA⟩ :=
    entry_bounded_progress pa sourceA clockA keysA regionsA lowA upA imagesA sepA clearA
  obtain ⟨fb, eb, rb, pcb, _, _, _, _, progressB⟩ :=
    entry_bounded_progress pb sourceB clockB keysB regionsB lowB upB imagesB sepB clearB
  obtain ⟨sameA, traceEqA⟩ := runA.finished_unique ra pcA pca
  obtain ⟨sameB, traceEqB⟩ := runB.finished_unique rb pcB pcb
  subst fa; subst ea; subst fb; subst eb
  intro ua ub traceA traceB prefixA prefixB len
  obtain ⟨_, _, _, suffixA, splitA, _⟩ := progressA ua traceA prefixA
  obtain ⟨_, _, _, suffixB, splitB, _⟩ := progressB ub traceB prefixB
  have left : events.take traceA.length = traceA := by rw [splitA]; simp
  have right : events.take traceB.length = traceB := by rw [splitB]; simp
  exact left.symm.trans ((congrArg (List.take · events) len).trans right)

end Discv5.SessionPut.X86_64
