import Proofs.Discv5ShellSendARM64MacOSPreamble
import Equal.Discv5ShellSockaddrARM64MacOS

namespace Discv5.ShellSend.ARM64.MacOS

open Arm64 Discv5.Baseline
open Discv5.ShellSockaddr.ARM64 (writeAt)

set_option maxRecDepth 5000
set_option maxHeartbeats 4000000

def toChild (s : State) : State := (p16 s).setPC (sitePC s.pc 17)
def a18 (s : State) := regAt s 18 0 (s.readReg64 .x1 + 16#64) (toChild s)
def a19 (s : State) := regAt s 19 1 ((a18 s).mem.read64 ((context s).base + 8#64)) (a18 s)
def a20 (s : State) := regAt s 20 2 (sockaddrAddress s) (a19 s)
def atChild (s : State) := ((a20 s).writeReg64 .lr (childReturn s.pc)).setPC (childBase s.pc)

theorem sendBranch {loader table socket dest payload s} (entry : Entry loader table socket (.send dest payload) s) :
    pBranch s = toChild s := by
  have kind : (p15 s).readReg64 (.gpr 10) = 1#64 :=
    (kindRead entry).trans entry.actionEncoding.1
  unfold pBranch toChild
  rw [if_pos kind]

theorem childFrame {loader table socket dest payload s} (entry : Entry loader table socket (.send dest payload) s) :
    MemoryFrame loader s (atChild s) := by
  exact preambleFrame entry

def childCallTrace (s : State) : List Observation :=
  [.ordinary ⟨sitePC s.pc 17, none, none⟩,
   .ordinary ⟨sitePC s.pc 18, some ((context s).base + 8, 8), none⟩,
   .ordinary ⟨sitePC s.pc 19, none, none⟩,
   .ordinary ⟨sitePC s.pc 20, none, none⟩]

theorem walkToChild {loader table socket dest payload s} (entry : Entry loader table socket (.send dest payload) s)
    (env : Environment) :
    Replay env loader s.pc (continuation s) .idle (pBranch s) (childCallTrace s) [] .idle (atChild s) := by
  have stable : MemoryFrame loader s (toChild s) := childFrame entry
  have word := read_permission (t := a18 s) stable (entry.read (context s) (by simp))
    (off := 8) (width := 8) (by change 16 ≤ 64; decide)
  have eval17 : (program s.pc).evalInst instructions[17]! (toChild s) = a18 s := by
    exact (Discv5.Bucket.ARM64.add_imm s.pc (toChild s) .x0 (.gpr 20) 16).trans
      (reg_next s (toChild s) 17 0 _ rfl)
  have eval18 : (program s.pc).evalInst instructions[18]! (a18 s) = a19 s := by
    refine (Discv5.ShellSockaddr.ARM64.eval_load64 .macos s.pc (a18 s) 1 19 8 word).trans ?_
    show ((a18 s).writeReg64 .x1 _).advancePC = _
    exact reg_next s (a18 s) 18 1 _ rfl
  have eval19 : (program s.pc).evalInst instructions[19]! (a19 s) = a20 s := by
    exact (Discv5.Bucket.ARM64.add_imm s.pc (a19 s) .x2 .sp 64).trans
      (reg_next s (a19 s) 19 2 _ rfl)
  have eval20 : (program s.pc).evalInst instructions[20]! (a20 s) = atChild s := by
    change ((a20 s).writeReg64 .lr ((a20 s).pc + 4#64)).setPC ((a20 s).pc + (-896#64)) = _
    have target : sitePC s.pc 20 + (-896#64) = childBase s.pc := by
      unfold childBase sitePC
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
    have next : sitePC s.pc 20 + 4#64 = childReturn s.pc :=
      Discv5.ShellSockaddr.ARM64.site_advance _ _
    change ((a20 s).writeReg64 .lr (sitePC s.pc 20 + 4#64)).setPC (sitePC s.pc 20 + (-896#64)) = _
    rw [target, next]
    rfl
  have go17 := retire entry env .idle (u := toChild s) ⟨17, by decide⟩ stable entry.running rfl eval17
  have go18 := retire entry env .idle (u := a18 s) ⟨18, by decide⟩ stable entry.running rfl eval18
  have go19 := retire entry env .idle (u := a19 s) ⟨19, by decide⟩ stable entry.running rfl eval19
  have go20 := retire entry env .idle (u := a20 s) ⟨20, by decide⟩ stable entry.running rfl eval20
  rw [sendBranch entry]
  have full := go17.append (go18.append (go19.append go20))
  exact full


private theorem childCodeAt {loader table socket dest payload s}
    (entry : Entry loader table socket (.send dest payload) s) :
    Discv5.ShellSockaddr.ARM64.ImageLoaded .macos (childBase s.pc) (atChild s).mem := by
  intro i
  obtain ⟨alignment, executable, word⟩ := entry.childImage i
  have stable (j : Nat) (fits : j < 4) :
      (atChild s).mem.cells (Discv5.ShellSockaddr.ARM64.sitePC (childBase s.pc) i.val + BitVec.ofNat 64 j) =
        s.mem.cells (Discv5.ShellSockaddr.ARM64.sitePC (childBase s.pc) i.val + BitVec.ofNat 64 j) := by
    apply code_byte entry (childFrame entry) _ ∘ Or.inr
    apply offset_span entry.childCodeValid (off := 4 * i.val) (width := 4) _ j fits
    change 4 * i.val + 4 ≤ 164
    have inside := i.isLt
    change i.val < 41 at inside
    omega
  exact ⟨alignment, (Discv5.ENREndpoint.ARM64.allPerm_same _ _ _ stable).trans executable,
    (Discv5.ENREndpoint.ARM64.read32_same _ stable).trans word⟩

private theorem subregion_valid {r : Region} (valid : r.Valid) {off width : Nat}
    (fits : off + width ≤ r.size) : (Region.mk (r.base + BitVec.ofNat 64 off) width).Valid := by
  change (r.base + BitVec.ofNat 64 off).toNat + width ≤ 2 ^ 64
  change r.base.toNat + r.size ≤ 2 ^ 64 at valid
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have first := Nat.mod_le off (2 ^ 64)
  have second := Nat.mod_le (r.base.toNat + off % (2 ^ 64)) (2 ^ 64)
  omega

private theorem outsideInput {loader table socket dest payload s}
    (entry : Entry loader table socket (.send dest payload) s) {a : Address}
    (within : (actionStorage s (.send dest payload)).Contains a) : ¬mutable loader s a := by
  exact entry.liveOutside (r := actionStorage s (.send dest payload)) (by simp) within

private theorem childInputByte {loader table socket dest payload s}
    (entry : Entry loader table socket (.send dest payload) s) {off : Nat}
    (inside : off < 32) :
    (atChild s).mem.cells (s.readReg64 .x1 + 16#64 + BitVec.ofNat 64 off) =
      s.mem.cells (s.readReg64 .x1 + 16#64 + BitVec.ofNat 64 off) := by
  apply (childFrame entry).1 _ ∘ outsideInput entry
  exact offset_span (entry.validData (actionStorage s (.send dest payload)) (by simp))
    (off := 16) (width := 32) (by change 48 ≤ 56 + payload.length; omega) off inside

private theorem childInputWord {loader table socket dest payload s}
    (entry : Entry loader table socket (.send dest payload) s) {off : Nat}
    (fits : off + 8 ≤ 32) :
    (atChild s).mem.read64 (s.readReg64 .x1 + 16#64 + BitVec.ofNat 64 off) =
      s.mem.read64 (s.readReg64 .x1 + 16#64 + BitVec.ofNat 64 off) := by
  apply Discv5.ENREndpoint.ARM64.read64_same
  intro j within
  rw [BitVec.add_assoc (s.readReg64 .x1 + 16#64), ← BitVec.ofNat_add]
  exact childInputByte entry (by omega)

private theorem childInputOctet {loader table socket dest payload s}
    (entry : Entry loader table socket (.send dest payload) s) {off : Nat} (inside : off < 32) :
    (atChild s).mem.read8 (s.readReg64 .x1 + 16#64 + BitVec.ofNat 64 off) =
      s.mem.read8 (s.readReg64 .x1 + 16#64 + BitVec.ofNat 64 off) := by
  simp only [Memory.read8, childInputByte entry inside]

theorem childEncoding {loader table socket dest payload s}
    (entry : Entry loader table socket (.send dest payload) s) :
    Discv5.ShellSockaddr.ARM64.Encoded (atChild s) dest := by
  have encoding := entry.actionEncoding.2.1
  have typeWord := childInputWord entry (off := 8) (by decide)
  have portWord := childInputWord entry (off := 0) (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at portWord
  cases dest with
  | ipv4 e p =>
    exact ⟨encoding.1, typeWord.trans encoding.2.1, portWord.trans encoding.2.2.1,
      fun i => (childInputOctet entry (off := 16 + i.val) (by have := i.isLt; omega)).trans (encoding.2.2.2.1 i),
      fun i hi => (childInputOctet entry (off := 20 + i) (by omega)).trans (encoding.2.2.2.2 i hi)⟩
  | ipv6 e p =>
    exact ⟨encoding.1, typeWord.trans encoding.2.1, portWord.trans encoding.2.2.1,
      fun i => (childInputOctet entry (off := 16 + i.val) (by have := i.isLt; omega)).trans (encoding.2.2.2 i)⟩


private theorem childReturnOutside {loader table socket dest payload s}
    (entry : Entry loader table socket (.send dest payload) s) :
    ¬Discv5.ShellSockaddr.ARM64.Within (childBase s.pc) 164 (childReturn s.pc) := by
  rintro ⟨i, inside, h⟩
  have lower := entry.codeRoom
  have upper := entry.codeValid
  change s.pc.toNat + 164 ≤ 2 ^ 64 at upper
  change s.pc + BitVec.ofNat 64 84 = s.pc - 816#64 + BitVec.ofNat 64 i at h
  have equal := congrArg BitVec.toNat h
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_sub_of_le (by exact lower)] at equal
  rw [show (84#64).toNat = 84 from rfl, show (816#64).toNat = 816 from rfl,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)] at equal
  change (s.pc.toNat + 84) % 2 ^ 64 = (s.pc.toNat - 816 + i) % 2 ^ 64 at equal
  rw [Nat.mod_eq_of_lt (by omega : s.pc.toNat + 84 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : s.pc.toNat - 816 + i < 2 ^ 64)] at equal
  omega

theorem childEntry {loader table socket dest payload s}
    (entry : Entry loader table socket (.send dest payload) s) :
    Discv5.ShellSockaddr.ARM64.Entry .macos (atChild s) := by
  have stable := childFrame entry
  have input := entry.validData (actionStorage s (.send dest payload)) (by simp)
  have stack := entry.validData (frame s) (by simp)
  have inputFits : 16 + 32 ≤ (actionStorage s (.send dest payload)).size := by
    change 48 ≤ 56 + payload.length
    omega
  have outputFits : 64 + 32 ≤ (frame s).size := by change 96 ≤ 192; decide
  have returning := code_at entry stable ⟨21, by decide⟩
  refine ⟨childCodeAt entry, entry.running, entry.childCodeValid,
    subregion_valid input inputFits, subregion_valid stack outputFits,
    read_permission stable (entry.read _ (by simp)) inputFits,
    write_permission stable (entry.write _ (by simp)) outputFits,
    ?_, ?_, childReturnOutside entry, returning.1, returning.2.1, frame_aligned entry, ?_⟩
  · intro a inBytes inDestination
    obtain ⟨i, width, rfl⟩ := inBytes
    obtain ⟨j, fits, hd⟩ := inDestination
    have readIn := offset_span input inputFits i width
    have written := offset_span stack outputFits j fits
    change (actionStorage s (.send dest payload)).base + 16#64 + BitVec.ofNat 64 i =
      (frame s).base + 64#64 + BitVec.ofNat 64 j at hd
    rw [hd] at readIn
    exact (entry.liveOutside (r := actionStorage s (.send dest payload)) (by simp) readIn) (.inl (.inl written))
  · intro a inCode inDestination
    obtain ⟨i, width, rfl⟩ := inCode
    obtain ⟨j, fits, hd⟩ := inDestination
    have readIn := Discv5.Bucket.ARM64.offset_in entry.childCodeValid (i := i) width
    have written := offset_span stack outputFits j fits
    change (childCode s).base + BitVec.ofNat 64 i =
      (frame s).base + 64#64 + BitVec.ofNat 64 j at hd
    rw [hd] at readIn
    exact (entry.liveOutside (r := childCode s) (by simp [executableRegions]) readIn) (.inl (.inl written))
  · have enc := childEncoding entry
    cases dest
    · exact .inl enc.2.1
    · exact .inr enc.2.1


theorem childContinuation {loader table socket dest payload s}
    (entry : Entry loader table socket (.send dest payload) s) (env : Environment) :
    ∃ trace t,
      Discv5.ShellSockaddr.ARM64.Completed .macos (childBase s.pc) (childReturn s.pc) (atChild s) trace t ∧
      Replay env loader s.pc (continuation s) .idle (atChild s) (trace.map Observation.child) [] .idle t ∧
      trace.length ≤ 24 := by
  have checked := ARM64.MacOS.discv5_shell_sockaddr.equal
  obtain ⟨t, trace, completed, bound, _⟩ := checked.termination _ (childEntry entry)
  refine ⟨trace, t, completed, ?_, bound⟩
  have away : (atChild s).pc ≠ continuation s := by
    intro h
    apply entry.returnOutside.2
    rw [← h]
    have ok := Discv5.Bucket.ARM64.offset_in entry.childCodeValid (i := 0)
      (by change 0 < 164; decide)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at ok
    exact ok
  simpa only [List.append_nil] using
    (Replay.child (env := env) rfl away completed (.done .idle t))

private theorem childInputOutputFrame {loader table socket dest payload s t trace}
    (entry : Entry loader table socket (.send dest payload) s)
    (done : Discv5.ShellSockaddr.ARM64.Completed .macos (childBase s.pc) (childReturn s.pc) (atChild s) trace t) :
    (∀ p, ¬mutable loader s p → t.mem.cells p = s.mem.cells p) ∧ (∀ p, t.mem.perm p = s.mem.perm p) := by
  have checked := ARM64.MacOS.discv5_shell_sockaddr.equal
  have frameProof := (checked.memorySafety _ _ _ (childEntry entry) done).2
  have before := childFrame entry
  refine ⟨?_, fun p => (frameProof.2 p).trans (before.2.1 p)⟩
  intro p away
  have childAway : ¬Discv5.ShellSockaddr.ARM64.Within
      (Discv5.ShellSockaddr.ARM64.output (atChild s)) 32 p := by
    rintro ⟨i, hi, rfl⟩
    apply away ∘ Or.inl ∘ Or.inl
    exact offset_span (entry.validData (frame s) (by simp)) (off := 64) (width := 32)
      (by change 96 ≤ 192; decide) i hi
  exact (frameProof.1 p childAway).trans (before.1 p away)

private theorem childWriteMemoryRead (u : State) (p : Address) (n : Nat)
    (readable : u.mem.canRead p n = true) :
    (Discv5.ShellSockaddr.ARM64.MacOS.nativeMemory u).canRead p n = true := by
  open Discv5.ShellSockaddr.ARM64 in
  have clear : (cleared u).mem.canRead p n = true := by
    change (_ : Memory).canRead p n = true
    repeat apply word_readable
    exact readable
  unfold Discv5.ShellSockaddr.ARM64.MacOS.nativeMemory
  split
  · unfold Discv5.ShellSockaddr.ARM64.MacOS.v4Memory
    change (((_ : Memory).write32 _ _).canRead p n) = true
    unfold Memory.write32 Memory.write16
    repeat apply Discv5.Model.NodeRemove.ARM64.write8_canRead
    exact readable
  · split
    · unfold Discv5.ShellSockaddr.ARM64.MacOS.v6Memory
      split
      · repeat apply word_readable
        unfold Discv5.ShellSockaddr.ARM64.MacOS.v6Header Memory.write16
        repeat apply Discv5.Model.NodeRemove.ARM64.write8_canRead
        exact readable
      · unfold Discv5.ShellSockaddr.ARM64.MacOS.v6Header Memory.write32 Memory.write16
        repeat apply Discv5.Model.NodeRemove.ARM64.write8_canRead
        exact readable
    · exact clear

theorem afterChildFrame {loader table socket dest payload s t trace}
    (entry : Entry loader table socket (.send dest payload) s)
    (done : Discv5.ShellSockaddr.ARM64.Completed .macos (childBase s.pc) (childReturn s.pc) (atChild s) trace t) :
    MemoryFrame loader s t := by
  obtain ⟨cells, permissions⟩ := childInputOutputFrame entry done
  refine ⟨cells, permissions, ?_⟩
  intro p n readable
  have mem := (Discv5.ShellSockaddr.ARM64.MacOS.complete (childEntry entry) done).written
  rw [mem]
  exact childWriteMemoryRead (atChild s) p n ((childFrame entry).2.2 p n readable)

end Discv5.ShellSend.ARM64.MacOS
