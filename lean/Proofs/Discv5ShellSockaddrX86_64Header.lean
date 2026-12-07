import Proofs.Discv5ShellSockaddrX86_64Prepare

namespace Discv5.ShellSockaddr.X86_64

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)

def pad (profile : Profile) : Nat := if profile = .macos then 2 else 0

def headerOffset (profile : Profile) (v6 : Bool) : Nat :=
  if v6 then 70 + pad profile else 42

def headerWidth (profile : Profile) : Nat := 5 + pad profile

def headerMemory (profile : Profile) (v6 : Bool) (s : Cpu) (m : Mem) : Mem :=
  match profile with
  | .linux | .windows => m.writeSize .w (output s + BitVec.ofNat 64 0) (familyWord profile v6)
  | .macos =>
    (m.writeSize .b (output s + BitVec.ofNat 64 0) (if v6 then 28 else 16)).writeSize .b
      (output s + BitVec.ofNat 64 1) (if v6 then 30 else 2)

def headerTrace (profile : Profile) (v6 : Bool) (s : Cpu) : List Access :=
  let off := headerOffset profile v6
  if profile = .macos then [writing s off 3 0 1, writing s (off+3) 4 1 1]
  else [writing s off 5 0 2]

theorem header_step {profile : Profile} {g : Grants} {s t : Cpu} (v6 : Bool) (entry : Entry profile g s)
    (cur : Cursor profile s (headerOffset profile v6) t) (dst : t.regs.rdx = output s) :
    let endOffset := headerOffset profile v6 + headerWidth profile
    let after := putMem t (headerMemory profile v6 s t.mem) (sitePC s.rip endOffset)
    Cursor profile s endOffset after ∧
      Segment profile s.rip (continuation s) t (headerTrace profile v6 s) after := by
  dsimp only
  cases profile with
  | linux =>
    have hit : At .linux (headerOffset .linux v6)
        ⟨.mov .w (memory .rdx 0) (.imm (familyWord .linux v6)), 5⟩ := by cases v6 <;> decide +kernel
    obtain ⟨next, edge⟩ := store entry cur .w (.imm (familyWord .linux v6))
      (.inr ⟨_, rfl⟩) 0 5 dst (by decide) hit
    cases v6 <;> exact ⟨next, edge⟩
  | windows =>
    have hit : At .windows (headerOffset .windows v6)
        ⟨.mov .w (memory .rdx 0) (.imm (familyWord .windows v6)), 5⟩ := by cases v6 <;> decide +kernel
    obtain ⟨next, edge⟩ := store entry cur .w (.imm (familyWord .windows v6))
      (.inr ⟨_, rfl⟩) 0 5 dst (by decide) hit
    cases v6 <;> exact ⟨next, edge⟩
  | macos =>
    have first : At .macos (headerOffset .macos v6)
        ⟨.mov .b (memory .rdx 0) (.imm (if v6 then 28 else 16)), 3⟩ := by cases v6 <;> decide +kernel
    have second : At .macos (headerOffset .macos v6 + 3)
        ⟨.mov .b (memory .rdx 1) (.imm (if v6 then 30 else 2)), 4⟩ := by cases v6 <;> decide +kernel
    obtain ⟨next, edge⟩ := store entry cur .b (.imm (if v6 then 28 else 16))
      (.inr ⟨_, rfl⟩) 0 3 dst (by decide) first
    obtain ⟨final, ending⟩ := store entry next .b (.imm (if v6 then 30 else 2))
      (.inr ⟨_, rfl⟩) 1 4 dst (by decide) second
    cases v6 <;> exact ⟨final, edge.append ending⟩

end Discv5.ShellSockaddr.X86_64
