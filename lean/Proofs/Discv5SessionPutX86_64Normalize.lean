import Proofs.Discv5SessionPutX86_64Return
namespace Discv5.SessionPut.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

def tailMemory (s : Cpu) : Mem :=
  let m1 := s.mem.writeSize .q (s.regs.r14 + 72#64) (s.mem.readSize .q s.regs.r12)
  let m2 := m1.writeSize .q (s.regs.r14 + 80#64) (s.mem.readSize .q (s.regs.r12 + 8#64))
  let m3 := m2.writeSize .q (s.regs.r14 + 88#64) (s.mem.readSize .q s.regs.r13)
  let m4 := m3.writeSize .q (s.regs.r14 + 96#64) (s.mem.readSize .q (s.regs.r13 + 8#64))
  let m5 := m4.writeSize .q (s.regs.r14 + 104#64) 0
  m5.writeSize .q (s.regs.r14 + 64#64)
    (Discv5.SessionPut.saturatedMarker (s.mem.readSize .q (s.regs.r15 + 24#64)))

def TailSources (s : Cpu) : List Address :=
  [s.regs.r12, s.regs.r12 + 8#64, s.regs.r13, s.regs.r13 + 8#64, s.regs.r15 + 24#64]

theorem normalized_write_tail {base stop : Address} {s : Cpu}
    (cursor : Cursor base (37 : Site) s) (away : ∀ site : Site, sitePC base site ≠ stop)
    (codeApart : ∀ off ∈ [64#64, 72#64, 80#64, 88#64, 96#64, 104#64],
      ∀ n < Image.x86_64.length, ∀ m < 8,
      base + BitVec.ofNat 64 n ≠ s.regs.r14 + off + BitVec.ofNat 64 m)
    (sourceApart : ∀ src ∈ TailSources s,
      ∀ i < 8, ∀ off ∈ [72#64, 80#64, 88#64, 96#64, 104#64], ∀ j < 8,
        src + BitVec.ofNat 64 i ≠ s.regs.r14 + off + BitVec.ofNat 64 j) :
    ∃ t events, Replay base stop s events t ∧ Cursor base (50 : Site) t ∧
      t.mem = tailMemory s ∧ t.regs.r14 = s.regs.r14 ∧ LoopKept s t := by
  obtain ⟨a, b, c, d, z, t, events, run, ct, ma, mb, mc, md, mz, mt, tr, kept⟩ :=
    write_tail cursor away codeApart
  have apart (src : Address) (hsrc : src ∈ TailSources s) (off : Address)
      (hoff : off ∈ [72#64, 80#64, 88#64, 96#64, 104#64]) :
      ∀ i < 8, ∀ j < 8, src + BitVec.ofNat 64 i ≠ s.regs.r14 + off + BitVec.ofNat 64 j :=
    fun i hi j hj => sourceApart src hsrc i hi off hoff j hj
  have readA (src : Address) (hsrc : src ∈ TailSources s) :
      a.mem.readSize .q src = s.mem.readSize .q src := by
    rw [ma]
    exact word_read_after_store s.mem src (s.regs.r14 + 72#64)
      (s.mem.readSize .q (s.regs.r12 + 0#64)) (apart src hsrc 72 (by simp))
  have readB (src : Address) (hsrc : src ∈ TailSources s) :
      b.mem.readSize .q src = s.mem.readSize .q src := by
    rw [mb]
    exact (word_read_after_store a.mem src (s.regs.r14 + 80#64)
      (a.mem.readSize .q (s.regs.r12 + 8#64)) (apart src hsrc 80 (by simp))).trans (readA src hsrc)
  have readC (src : Address) (hsrc : src ∈ TailSources s) :
      c.mem.readSize .q src = s.mem.readSize .q src := by
    rw [mc]
    exact (word_read_after_store b.mem src (s.regs.r14 + 88#64)
      (b.mem.readSize .q (s.regs.r13 + 0#64)) (apart src hsrc 88 (by simp))).trans (readB src hsrc)
  have readD (src : Address) (hsrc : src ∈ TailSources s) :
      d.mem.readSize .q src = s.mem.readSize .q src := by
    rw [md]
    exact (word_read_after_store c.mem src (s.regs.r14 + 96#64)
      (c.mem.readSize .q (s.regs.r13 + 8#64)) (apart src hsrc 96 (by simp))).trans (readC src hsrc)
  have readZ : z.mem.readSize .q (s.regs.r15 + 24#64) = s.mem.readSize .q (s.regs.r15 + 24#64) := by
    rw [mz]
    exact (word_read_after_store d.mem (s.regs.r15 + 24#64) (s.regs.r14 + 104#64) 0
      (apart _ (by simp [TailSources]) 104 (by simp))).trans (readD _ (by simp [TailSources]))
  have rb := readA (s.regs.r12 + 8#64) (by simp [TailSources])
  have rc := readB s.regs.r13 (by simp [TailSources])
  have rd := readC (s.regs.r13 + 8#64) (by simp [TailSources])
  refine ⟨t, events, run, ct, ?_, tr, kept⟩
  rw [mt, readZ, mz, md, rd, mc]
  simp only [BitVec.add_zero] at ma ⊢
  rw [rc, mb, rb, ma]
  rfl


theorem byte_read_after_store (mem : Mem) (dest value q : Address)
    (apart : ∀ j < 8, q ≠ dest + BitVec.ofNat 64 j) :
    (mem.writeSize .q dest value).read q = mem.read q := by
  simpa [Mem.writeSize, Size.bytes] using
    Discv5.Bucket.X86_64.writeN_outside mem dest q value 8 apart

theorem tailMemory_frame (s : Cpu) (q : Address)
    (apart : ∀ off ∈ [64#64, 72#64, 80#64, 88#64, 96#64, 104#64],
      ∀ j < 8, q ≠ s.regs.r14 + off + BitVec.ofNat 64 j) :
    (tailMemory s).read q = s.mem.read q := by
  let m1 := s.mem.writeSize .q (s.regs.r14 + 72#64) (s.mem.readSize .q s.regs.r12)
  let m2 := m1.writeSize .q (s.regs.r14 + 80#64) (s.mem.readSize .q (s.regs.r12 + 8#64))
  let m3 := m2.writeSize .q (s.regs.r14 + 88#64) (s.mem.readSize .q s.regs.r13)
  let m4 := m3.writeSize .q (s.regs.r14 + 96#64) (s.mem.readSize .q (s.regs.r13 + 8#64))
  let m5 := m4.writeSize .q (s.regs.r14 + 104#64) 0
  change (m5.writeSize .q (s.regs.r14 + 64#64)
    (Discv5.SessionPut.saturatedMarker (s.mem.readSize .q (s.regs.r15 + 24#64)))).read q = _
  calc
    _ = m5.read q := byte_read_after_store _ _ _ _ (apart 64 (by simp))
    _ = m4.read q := byte_read_after_store _ _ _ _ (apart 104 (by simp))
    _ = m3.read q := byte_read_after_store _ _ _ _ (apart 96 (by simp))
    _ = m2.read q := byte_read_after_store _ _ _ _ (apart 88 (by simp))
    _ = m1.read q := byte_read_after_store _ _ _ _ (apart 80 (by simp))
    _ = s.mem.read q := byte_read_after_store _ _ _ _ (apart 72 (by simp))

theorem normalized_tail_exit {base stop : Address} {s : Cpu}
    (cursor : Cursor base (37 : Site) s) (away : ∀ site : Site, sitePC base site ≠ stop)
    (codeApart : ∀ off ∈ [64#64, 72#64, 80#64, 88#64, 96#64, 104#64],
      ∀ n < Image.x86_64.length, ∀ m < 8,
      base + BitVec.ofNat 64 n ≠ s.regs.r14 + off + BitVec.ofNat 64 m)
    (stackApart : ∀ k < 64, ∀ off ∈ [64#64, 72#64, 80#64, 88#64, 96#64, 104#64], ∀ j < 8,
      s.regs.rsp + BitVec.ofNat 64 k ≠ s.regs.r14 + off + BitVec.ofNat 64 j)
    (sourceApart : ∀ src ∈ TailSources s,
      ∀ i < 8, ∀ off ∈ [72#64, 80#64, 88#64, 96#64, 104#64], ∀ j < 8,
        src + BitVec.ofNat 64 i ≠ s.regs.r14 + off + BitVec.ofNat 64 j)
    (canonicalReturn : canonical (s.mem.readSize .q (s.regs.rsp + 56#64)) = true) :
    ∃ t events, Replay base stop s events t ∧
      t.rip = s.mem.readSize .q (s.regs.rsp + 56#64) ∧
      t.regs.rsp = s.regs.rsp + 64#64 ∧ t.regs.rax = s.regs.r14 ∧
      t.mem = tailMemory s := by
  obtain ⟨w, before, run, cw, memory, chosen, kept⟩ := normalized_write_tail cursor away codeApart sourceApart
  have stackRead (k : Nat) (bound : k + 8 ≤ 64) :
      w.mem.readSize .q (s.regs.rsp + BitVec.ofNat 64 k) =
        s.mem.readSize .q (s.regs.rsp + BitVec.ofNat 64 k) := by
    unfold Mem.readSize
    apply Discv5.IPLAN.X86_64.readN_eq
    intro i hi
    have hi' : i < 8 := by simpa using hi
    rw [memory]
    apply tailMemory_frame
    intro off hoff j hj
    have h := stackApart (k + i) (by omega) off hoff j hj
    simpa [BitVec.ofNat_add, BitVec.add_assoc] using h
  have sp : w.regs.rsp = s.regs.rsp := kept.2.2.2.2.2
  have ret : canonical (w.mem.readSize .q (w.regs.rsp + 56#64)) = true := by
    rw [sp, stackRead 56 (by omega)]
    exact canonicalReturn
  obtain ⟨t, after, exit, pc, finalSP, value, mem, _⟩ := exit_run cw away ret
  exact ⟨t, before ++ after, run.append exit, by simpa [sp, stackRead 56 (by omega)] using pc,
    by simpa [sp] using finalSP, value.trans chosen, mem.trans memory⟩

end Discv5.SessionPut.X86_64
