import Models.Discv5ShellCloseX86_64WindowsImage
import Reference.Discv5ShellCloseWindows
import Std.Tactic.BVDecide

namespace Discv5.ShellClose.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.ShellClose.Windows (Completion Context Request Lifecycle)

structure ImportTargets where
  close : Val
  cleanup : Val

/-- The Win64 boundary can change the native volatile state and its own
32-byte home area. Neither API receives a caller-owned memory argument. -/
structure ReturnState where
  completion : Completion
  upperResult : BitVec 32
  rcx : Val
  rdx : Val
  r8 : Val
  r9 : Val
  r10 : Val
  r11 : Val
  flags : Flags
  vectors : Xmms
  mxcsr : BitVec 32
  mmx : Mmxs
  homeWrites : List (Fin 32 × BitVec 8)

def ReturnState.writeHome (c : ReturnState) (sp : Val) (m : Mem) : Mem :=
  c.homeWrites.foldl (fun data (i, byte) => data.write (sp + 8 + BitVec.ofNat 64 i.val) byte) m

def ReturnState.finish (c : ReturnState) (s : Cpu) : Cpu :=
  {s with
    rip := s.mem.readSize .q s.regs.rsp
    regs := {s.regs with
      rax := c.upperResult ++ c.completion.result
      rcx := c.rcx, rdx := c.rdx, r8 := c.r8, r9 := c.r9, r10 := c.r10, r11 := c.r11
      rsp := s.regs.rsp + 8}
    flags := {c.flags with df := s.flags.df}
    xmm := {c.vectors with
      xmm6 := s.xmm.xmm6, xmm7 := s.xmm.xmm7, xmm8 := s.xmm.xmm8, xmm9 := s.xmm.xmm9
      xmm10 := s.xmm.xmm10, xmm11 := s.xmm.xmm11, xmm12 := s.xmm.xmm12
      xmm13 := s.xmm.xmm13, xmm14 := s.xmm.xmm14, xmm15 := s.xmm.xmm15}
    mxcsr := (s.mxcsr &&& 0xffffffc0#32) ||| (c.mxcsr &&& 0x3f#32)
    mmx := c.mmx
    mem := c.writeHome s.regs.rsp s.mem}

def frame (s : Cpu) : Region := ⟨s.regs.rsp - 96, 96⟩
def context (s : Cpu) : Region := ⟨s.regs.rdi, 64⟩
def returnSlot (s : Cpu) : Region := ⟨s.regs.rsp, 8⟩
def continuation (s : Cpu) : Val := s.mem.readSize .q s.regs.rsp

def contextEncoded (address : Val) (s : Cpu) (c : Context) : Prop :=
  s.mem.readSize .q address = c.slot ∧ s.mem.readSize .q (address + 16) = c.life.encoding

def codeRegions (s : Cpu) : List Region :=
  [⟨s.rip, body.length⟩, ⟨closePC s.rip, 6⟩, ⟨cleanupPC s.rip, 6⟩]

def importRegions (s : Cpu) : List Region :=
  [⟨closeSlot s.rip, 8⟩, ⟨cleanupSlot s.rip, 8⟩]

def readBytes (m : Mem) (base : Val) (n : Nat) : List UInt8 :=
  (List.range n).map fun off => UInt8.ofBitVec (m.read (base + BitVec.ofNat 64 off))

structure Grants where
  readable : Val → Prop
  writable : Val → Prop
  executable : Val → Prop

def Span (grant : Val → Prop) (base : Val) (length : Nat) : Prop :=
  ∀ off < length, grant (base + BitVec.ofNat 64 off) ∧ canonical (base + BitVec.ofNat 64 off) = true

structure Entry (access : Grants) (imports : ImportTargets) (c : Context) (s : Cpu) : Prop where
  live : s.ms = none
  direction : s.flags.df = false
  bodyLoaded : readBytes s.mem s.rip body.length = body
  closeLoaded : readBytes s.mem (closePC s.rip) closeThunk.length = closeThunk
  cleanupLoaded : readBytes s.mem (cleanupPC s.rip) cleanupThunk.length = cleanupThunk
  closeValue : s.mem.readSize .q (closeSlot s.rip) = imports.close
  cleanupValue : s.mem.readSize .q (cleanupSlot s.rip) = imports.cleanup
  contextValue : contextEncoded (context s).base s c
  lifecycle : c.Valid
  stackAligned : s.regs.rsp.toNat % 16 = 8
  enoughStack : 96 ≤ s.regs.rsp.toNat
  contextAligned : (context s).base.toNat % 8 = 0
  nextStack : canonical (s.regs.rsp + 8) = true
  valid : ∀ r ∈ codeRegions s ++ importRegions s ++ [frame s, context s, returnSlot s], r.Valid
  stable : ∀ r ∈ codeRegions s ++ importRegions s ++ [returnSlot s],
    r.Disjoint (frame s) ∧ r.Disjoint (context s)
  frameContextApart : (frame s).Disjoint (context s)
  codeGrant : ∀ r ∈ codeRegions s, Span access.executable r.base r.size
  readGrant : ∀ r ∈ importRegions s ++ [frame s, context s, returnSlot s], Span access.readable r.base r.size
  writeGrant : ∀ r ∈ [frame s, context s], Span access.writable r.base r.size
  distinct : imports.close ≠ imports.cleanup ∧ continuation s ≠ imports.close ∧
    continuation s ≠ imports.cleanup
  targetsOutside : ∀ r ∈ codeRegions s ++ importRegions s ++ [frame s, context s, returnSlot s],
    ¬r.Contains imports.close ∧ ¬r.Contains imports.cleanup ∧ ¬r.Contains (continuation s)
  targetsExecutable : Span access.executable imports.close 1 ∧ Span access.executable imports.cleanup 1 ∧
    Span access.executable (continuation s) 1

structure Observation where
  pc : Val
  width : Nat
  reads : Option (Val × Nat)
  writes : Option (Val × Nat)
  home : List Val
  request : Option Request
  deriving DecidableEq

def observe (s : Cpu) (i : Instr) : Observation :=
  match i.op with
  | .push _ _ | .call _ => ⟨s.rip, i.len, none, some (s.regs.rsp - 8, 8), [], none⟩
  | .pop _ _ | .ret => ⟨s.rip, i.len, some (s.regs.rsp, 8), none, [], none⟩
  | .mov .q _ (.mem _) => ⟨s.rip, i.len, some (s.regs.rbx, 8), none, [], none⟩
  | .mov .q (.mem ea) _ => ⟨s.rip, i.len, none, some (s.regs.rbx + ea.disp, 8), [], none⟩
  | .bin .cmp .q (.mem _) _ => ⟨s.rip, i.len, some (s.regs.rbx + 16, 8), none, [], none⟩
  | .jmp (.indirect (.mem ea)) => ⟨s.rip, i.len, some (s.rip + 6 + ea.disp, 8), none, [], none⟩
  | _ => ⟨s.rip, i.len, none, none, [], none⟩

def observeAPI (c : ReturnState) (s : Cpu) (request : Request) : Observation :=
  ⟨s.rip, 0, some (s.regs.rsp, 8), none,
    c.homeWrites.map (fun (i, _) => s.regs.rsp + 8 + BitVec.ofNat 64 i.val), some request⟩

def sites (base : Val) : List (Val × Nat) :=
  let widths := chunks.map List.length
  let offsets := widths.scanl Nat.add 0
  (offsets.zip widths).map (fun (off, len) => (base + BitVec.ofNat 64 off, len)) ++
  [(closePC base, closeThunk.length), (cleanupPC base, cleanupThunk.length)]

def fetchWidth (entry : Cpu) (addr : Val) : Option Nat :=
  ((sites entry.rip).find? (fun pair => pair.1 == addr)).map Prod.snd

def fetch (entry s : Cpu) : Option Instr := do
  let width ← fetchWidth entry s.rip
  let decoded ← decode (readBytes s.mem s.rip width)
  if decoded.len = width then some decoded else none

structure Replies where
  close : ReturnState
  cleanup : ReturnState

inductive Replay (entry : Cpu) (imports : ImportTargets) (replies : Replies) :
    Cpu → List Observation → List (Request × Completion) → Cpu → Prop
  | nil (s : Cpu) : Replay entry imports replies s [] [] s
  | native {s t u : Cpu} {trace effects} (i : Instr)
      (live : s.ms = none) (running : s.rip ≠ continuation entry)
      (apart : s.rip ≠ imports.close ∧ s.rip ≠ imports.cleanup)
      (mapped : ∃ r ∈ codeRegions entry, r.Contains s.rip)
      (fetched : fetch entry s = some i)
      (retired : step i s = t)
      (tail : Replay entry imports replies t trace effects u) :
      Replay entry imports replies s (observe s i :: trace) effects u
  | close {s u : Cpu} {trace effects}
      (live : s.ms = none) (pc : s.rip = imports.close)
      (tail : Replay entry imports replies (replies.close.finish s) trace effects u) :
      Replay entry imports replies s (observeAPI replies.close s (.closeSocket s.regs.rcx) :: trace)
        ((.closeSocket s.regs.rcx, replies.close.completion) :: effects) u
  | cleanup {s u : Cpu} {trace effects}
      (live : s.ms = none) (pc : s.rip = imports.cleanup)
      (tail : Replay entry imports replies (replies.cleanup.finish s) trace effects u) :
      Replay entry imports replies s (observeAPI replies.cleanup s .cleanup :: trace)
        ((.cleanup, replies.cleanup.completion) :: effects) u

def Finished (entry : Cpu) (imports : ImportTargets) (replies : Replies)
    (trace : List Observation) (effects : List (Request × Completion)) (u : Cpu) : Prop :=
  Replay entry imports replies entry trace effects u ∧ u.rip = continuation entry

theorem trace_requests {entry : Cpu} {imports : ImportTargets} {replies : Replies}
    {s u : Cpu} {trace : List Observation} {effects : List (Request × Completion)}
    (run : Replay entry imports replies s trace effects u) :
    trace.filterMap Observation.request = effects.map Prod.fst := by
  induction run with
  | nil => rfl
  | native i _ _ _ _ _ _ _ ih =>
    have empty (u : Cpu) : (observe u i).request = none := by
      unfold observe
      split <;> rfl
    simp only [List.filterMap_cons, empty, ih]
  | close _ _ _ ih => simp [observeAPI, ih]
  | cleanup _ _ _ ih => simp [observeAPI, ih]

theorem Replay.uniqueAtContinuation {entry : Cpu} {imports : ImportTargets}
    {replies : Replies} {s t u : Cpu} {lhs rhs : List Observation}
    {leftCalls rightCalls : List (Request × Completion)}
    (distinct : imports.close ≠ imports.cleanup ∧ continuation entry ≠ imports.close ∧
      continuation entry ≠ imports.cleanup)
    (left : Replay entry imports replies s lhs leftCalls t) (leftStop : t.rip = continuation entry)
    (right : Replay entry imports replies s rhs rightCalls u) (rightStop : u.rip = continuation entry) :
    lhs = rhs ∧ leftCalls = rightCalls ∧ t = u := by
  induction left generalizing rhs rightCalls u with
  | nil =>
    cases right with
    | nil => exact ⟨rfl, rfl, rfl⟩
    | native _ _ running _ _ _ _ _ => exact False.elim (running leftStop)
    | close _ atAPI _ => exact False.elim (distinct.2.1 (leftStop.symm.trans atAPI))
    | cleanup _ atAPI _ => exact False.elim (distinct.2.2 (leftStop.symm.trans atAPI))
  | native i _ running apart _ fetched retired _ ih =>
    cases right with
    | nil => exact False.elim (running rightStop)
    | native other _ _ _ _ fetched' retired' tail' =>
      rw [fetched] at fetched'
      have equal := Option.some.inj fetched'
      subst other
      cases retired
      cases retired'
      rcases ih leftStop tail' rightStop with ⟨rfl, rfl, rfl⟩
      exact ⟨rfl, rfl, rfl⟩
    | close _ atAPI _ => exact False.elim (apart.1 atAPI)
    | cleanup _ atAPI _ => exact False.elim (apart.2 atAPI)
  | close _ atAPI _ ih =>
    cases right with
    | nil => exact False.elim (distinct.2.1 (rightStop.symm.trans atAPI))
    | native _ _ _ apart _ _ _ _ => exact False.elim (apart.1 atAPI)
    | close _ _ tail' =>
      rcases ih leftStop tail' rightStop with ⟨rfl, rfl, rfl⟩
      exact ⟨rfl, rfl, rfl⟩
    | cleanup _ other _ => exact False.elim (distinct.1 (atAPI.symm.trans other))
  | cleanup _ atAPI _ ih =>
    cases right with
    | nil => exact False.elim (distinct.2.2 (rightStop.symm.trans atAPI))
    | native _ _ _ apart _ _ _ _ => exact False.elim (apart.2 atAPI)
    | close _ other _ => exact False.elim (distinct.1 (other.symm.trans atAPI))
    | cleanup _ _ tail' =>
      rcases ih leftStop tail' rightStop with ⟨rfl, rfl, rfl⟩
      exact ⟨rfl, rfl, rfl⟩

theorem native_result (c : ReturnState) (s : Cpu) :
    (c.finish s).regs.rax.truncate 32 = c.completion.result := by
  simp [ReturnState.finish]
  generalize c.completion.result = nativeStatus
  bv_decide

theorem native_rbx (c : ReturnState) (s : Cpu) : (c.finish s).regs.rbx = s.regs.rbx := rfl

end Discv5.ShellClose.X86_64.Windows
