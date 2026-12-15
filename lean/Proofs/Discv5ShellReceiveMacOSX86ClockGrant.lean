import Proofs.Discv5ShellReceiveMacOSX86SingleWait

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Bucket.X86_64 (spillAddress spillRegister continuation)
open Discv5.ShellReceive.X86_64.Linux (popInstruction popState)
open Discv5.Action.X86_64 (Access)

set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

namespace Clock
open Discv5.ShellNow.X86_64.MacOS
abbrev Rights := Discv5.ShellNow.X86_64.MacOS.Grants
abbrev Enabled := Discv5.ShellNow.X86_64.MacOS.Entry
abbrev Trace := List Discv5.ShellNow.X86_64.MacOS.Observation
abbrev Run := Discv5.ShellNow.X86_64.MacOS.Replay
end Clock

namespace Clock
open Discv5.ShellNow.X86_64.MacOS
open Discv5.Baseline (Region)

def belowEntry (s : Cpu) (a : Val) : Prop :=
  s.regs.rsp.toNat ≤ a.toNat + 288 ∧ a.toNat < s.regs.rsp.toNat

def clockBase (s : Cpu) := LocalCall.target s.rip .now
def clockLink (s : Cpu) := LocalCall.link s.rip .now

/-- The caller's original mapping and System V frame. These conditions
refer to the input memory, before any callee-saved pushes or CALL. -/
structure Mapping (s : Cpu) (api : Val) (g : Rights) : Prop where
  aligned : s.regs.rsp.toNat % 16 = 8
  lower : 288 ≤ s.regs.rsp.toNat
  frame : ∀ a, belowEntry s a → g.readable a ∧ g.writable a ∧ canonical a = true ∧
    ¬ (Discv5.ShellNow.X86_64.MacOS.text (clockBase s)).Contains a ∧ ¬ (Discv5.ShellNow.X86_64.MacOS.importSlot (clockBase s)).Contains a
  code : (Discv5.ShellNow.X86_64.MacOS.text (clockBase s)).Valid
  slot : (Discv5.ShellNow.X86_64.MacOS.importSlot (clockBase s)).Valid
  loaded : ∀ i < image.length,
    s.mem.read (clockBase s + BitVec.ofNat 64 i) = image[i]!.toBitVec
  eager : s.mem.readSize .q (Discv5.ShellNow.X86_64.MacOS.importSlot (clockBase s)).base = api
  execute : ∀ a, (Discv5.ShellNow.X86_64.MacOS.text (clockBase s)).Contains a → g.executable a ∧ canonical a = true
  read : ∀ a, (Discv5.ShellNow.X86_64.MacOS.importSlot (clockBase s)).Contains a → g.readable a ∧ canonical a = true
  native : canonical api = true ∧ g.executable api
  link : canonical (clockLink s) = true ∧ g.executable (clockLink s)
  separate : ¬ (Discv5.ShellNow.X86_64.MacOS.text (clockBase s)).Contains api ∧ api ≠ clockLink s
  outside : ¬ (Discv5.ShellNow.X86_64.MacOS.text (clockBase s)).Contains (clockLink s)

theorem frame_address {s : Cpu} (lower : 288 ≤ s.regs.rsp.toNat)
    {n : Nat} (upper : n ≤ 288) :
    (s.regs.rsp - BitVec.ofNat 64 n).toNat = s.regs.rsp.toNat - n := by
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  have bound := s.regs.rsp.isLt
  rw [Nat.mod_eq_of_lt (by omega : n < 2^64)]
  omega

theorem below_word {s : Cpu} (lower : 288 ≤ s.regs.rsp.toNat)
    {n : Nat} (bound : 8 ≤ n) (upper : n ≤ 288) (i : Nat) (small : i < 8) :
    belowEntry s (s.regs.rsp - BitVec.ofNat 64 n + BitVec.ofNat 64 i) := by
  unfold belowEntry
  rw [BitVec.toNat_add,frame_address lower upper,BitVec.toNat_ofNat]
  have top := s.regs.rsp.isLt
  omega

theorem preserved {s : Cpu} {exports : String → Val}
    (e : EntryLoans s exports) (lower : 288 ≤ s.regs.rsp.toNat)
    (a : Val) (fixed : ¬ belowEntry s a) :
    (clockChild s).mem.read a = s.mem.read a := by
  have far (n : Nat) (bound : 8 ≤ n) (upper : n ≤ 288) :
      WordApart (s.regs.rsp - BitVec.ofNat 64 n) a := by
    rintro i small rfl
    exact fixed (below_word lower bound upper i small)
  rw [(clock_link e).1]
  exact ((far 272 (by decide) (by decide)).read _ _).trans
    (spills_frame (fun i hi => far (8*(i+1)) (by omega) (by omega)) 6 (by decide))

end Clock

end Discv5.ShellReceive.MacOS.X86_64
