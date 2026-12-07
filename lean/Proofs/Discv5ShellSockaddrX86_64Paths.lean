import Proofs.Discv5ShellSockaddrX86_64Header

namespace Discv5.ShellSockaddr.X86_64

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 6000
set_option maxHeartbeats 6000000

def v4Port (profile : Profile) : Nat := headerOffset profile false + headerWidth profile
def v6Port (profile : Profile) : Nat := headerOffset profile true + headerWidth profile
def v6Check (profile : Profile) : Nat := 64 + pad profile
def failure (profile : Profile) : Nat := 132 + 2 * pad profile
def mappedCheck (profile : Profile) : Nat := 108 + 2 * pad profile

def v4Memory (profile : Profile) (s : Cpu) : Mem :=
  let before := (headerMemory profile false s (clearedMemory s)).writeSize .w
    (output s + BitVec.ofNat 64 2) (reversedPort s)
  before.writeSize .d (output s + BitVec.ofNat 64 4) (Value.trunc .d (s.mem.readSize .d (input s + 16#64)))

def v6BaseMemory (profile : Profile) (s : Cpu) : Mem :=
  (headerMemory profile true s (clearedMemory s)).writeSize .w (output s + BitVec.ofNat 64 2) (reversedPort s)

def v6Memory (profile : Profile) (s : Cpu) : Mem :=
  if tag s = 6#64 then
    let lower := (v6BaseMemory profile s).writeSize .q (output s + BitVec.ofNat 64 8) (s.mem.readSize .q (input s + 16#64))
    lower.writeSize .q (output s + BitVec.ofNat 64 16) (s.mem.readSize .q (input s + 24#64))
  else
    let mapped := (v6BaseMemory profile s).writeSize .w (output s + BitVec.ofNat 64 18) 65535
    mapped.writeSize .d (output s + BitVec.ofNat 64 20) (Value.trunc .d (s.mem.readSize .d (input s + 16#64)))

def v4Trace (profile : Profile) (s : Cpu) : List Access :=
  let p := v4Port profile
  prepareTrace s ++ [plain s 30 4, plain s 34 2, plain s 36 4, plain s 40 2] ++
    headerTrace profile false s ++
    [writing s p 5 2 2, reading s (p+5) 3 16 4, writing s (p+8) 3 4 4,
     plain s (p+11) 5, returning s (p+16)]

def v6Trace (profile : Profile) (s : Cpu) : List Access :=
  let p := v6Port profile
  let m := mappedCheck profile
  prepareTrace s ++ [plain s 30 4, plain s 34 2, plain s (v6Check profile) 4, plain s (v6Check profile+4) 2] ++
    headerTrace profile true s ++ [writing s p 5 2 2, plain s (p+5) 4, plain s (p+9) 2] ++
    if tag s = 6#64 then
      [reading s (p+11) 4 16 8, writing s (p+15) 4 8 8, reading s (p+19) 4 24 8,
       writing s (p+23) 4 16 8, plain s (p+27) 5, returning s (p+32)]
    else
      [plain s m 4, plain s (m+4) 2, writing s (m+6) 6 18 2, reading s (m+12) 3 16 4,
        writing s (m+15) 3 20 4, plain s (m+18) 5, returning s (m+23)]

def rejectTrace (profile : Profile) (s : Cpu) : List Access :=
  prepareTrace s ++ [plain s 30 4, plain s 34 2] ++
  (if family s = 4#64 then [plain s 36 4, plain s 40 2]
   else [plain s (v6Check profile) 4, plain s (v6Check profile+4) 2]) ++
  [plain s (failure profile) 2, returning s (failure profile+2)]

structure ResultPath (profile : Profile) (s : Cpu) (trace : List Access) (mem : Mem) (length : Address) : Prop where
  proved : ∃ final, Completed profile s.rip (continuation s) s trace final ∧
    Frame s final.mem ∧ final.mem = mem ∧ final.regs.rax = length ∧ Preserved s final ∧ Effects s final

private theorem get32_idempotent (v : Address) :
    Value.trunc .d (Value.writeView .d 0 v) = Value.trunc .d v := by
  simp [Value.trunc, Value.writeView, BitVec.and_assoc]

macro "prove_callee_frame" : tactic =>
  `(tactic|
    (intro r outside
     have h0 : r ≠ .rax := fun x => outside (x ▸ by simp)
     have h1 : r ≠ .rcx := fun x => outside (x ▸ by simp)
     have h2 : r ≠ .r8 := fun x => outside (x ▸ by simp)
     have h3 : r ≠ .r9 := fun x => outside (x ▸ by simp)
     have h4 : r ≠ .rsp := fun x => outside (x ▸ by simp)
     simp [putReg, putMem, compare, cleared, preparedRegisters, clearedRax, portRotated, portLoaded,
       tagLoaded, Cpu.undefBit, Regs.set, Regs.get] at *
     try cases r <;> simp_all))

theorem ipv4 {profile : Profile} {g : Grants} {s : Cpu} (entry : Entry profile g s)
    (family4 : family s = 4#64) (tag4 : tag s = 4#64) :
    ResultPath profile s (v4Trace profile s) (v4Memory profile s) 16 := by
  obtain ⟨ready, initial⟩ := prepare entry
  have firstA : At profile 30 (cmp .rsi 4) := by cases profile <;> decide +kernel
  have firstB : At profile (30+4) (branch (BitVec.ofNat 64 (v6Check profile-(30+6)))) := by cases profile <;> decide +kernel
  have firstBound : v6Check profile < profile.image.length := by cases profile <;> decide
  have firstForward : 30+6 ≤ v6Check profile := by cases profile <;> decide
  obtain ⟨afterFirst, a⟩ := cmp_branch entry ready .rsi 4 firstForward firstA firstB firstBound
  have choose1 : (cleared s).regs.get .rsi = 4 := family4
  simp only [if_pos choose1] at afterFirst a
  have checkA : At profile 36 (cmp .r8 4) := by cases profile <;> decide +kernel
  have checkB : At profile 40 (branch (BitVec.ofNat 64 (failure profile-42))) := by cases profile <;> decide +kernel
  have failBound : failure profile < profile.image.length := by cases profile <;> decide
  have failForward : 42 ≤ failure profile := by cases profile <;> decide
  have matched : afterFirst.state.regs.get .r8 = 4 := tag4
  obtain ⟨headed, b⟩ := cmp_branch entry afterFirst .r8 4 failForward checkA checkB failBound
  simp only [if_pos matched] at headed b
  obtain ⟨port, h⟩ := header_step false entry headed rfl
  have portAt : At profile (v4Port profile) storePort := by cases profile <;> decide +kernel
  have loadAt : At profile (v4Port profile+5) ip4Load := by cases profile <;> decide +kernel
  have destAt : At profile (v4Port profile+5+3) ⟨.mov .d (memory .rdx 4) (.reg .rcx), 3⟩ := by cases profile <;> decide +kernel
  have lenAt : At profile (v4Port profile+5+3+3) (setLength 16) := by cases profile <;> decide +kernel
  have retAt : At profile (v4Port profile+5+3+3+5) ⟨.ret, 1⟩ := by cases profile <;> decide +kernel
  obtain ⟨ip, w⟩ := store entry port .w (.reg .r9) (.inl ⟨_, rfl⟩) 2 5 rfl (by decide) portAt
  obtain ⟨dest, l⟩ := load entry ip .rcx .d 16 3 rfl (by decide) loadAt
  obtain ⟨len, r⟩ := store entry dest .d (.reg .rcx) (.inl ⟨_, rfl⟩) 4 3 rfl (by decide) destAt
  obtain ⟨ret, k⟩ := length_reg entry len 16 lenAt
  have stop := return_step entry ret retAt rfl
  have path := (initial.append (a.append (b.append (h.append (w.append (l.append (r.append (k.append stop)))))))).finish rfl
  refine ⟨?_⟩
  have normalized : Completed profile s.rip (continuation s) s (v4Trace profile s)
      { ret.state with regs := ret.state.regs.set .rsp (s.regs.rsp + 8#64), rip := continuation s } := by
    simpa only [v4Trace, List.append_assoc, List.cons_append, List.nil_append, Nat.add_assoc] using path
  refine ⟨_, normalized, ret.frame, ?_, rfl, ⟨entry.running, rfl, rfl, ?_⟩, ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
  · unfold v4Memory
    have same (old v : Address) : Value.trunc .d (Value.writeView .d old v) = Value.trunc .d v := by
      change Value.trunc .d (Value.writeView .d 0 v) = _
      exact get32_idempotent v
    change (_ : Mem).writeSize .d (output s + 4#64) (Value.trunc .d (Value.writeView .d 0 (s.mem.readSize .d (input s + 16#64)))) = _
    rw [same]
    rfl
  · prove_callee_frame

end Discv5.ShellSockaddr.X86_64
