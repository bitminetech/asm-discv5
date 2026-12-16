import Proofs.Discv5PacketEncodeX86_64Handshake
import Models.Discv5PacketEncodeCheck

namespace Discv5.PacketEncode.X86_64
open X86

set_option maxRecDepth 28000
set_option maxHeartbeats 3000000

variable {base : Val} {p : Children} {calls : CallWords} {s : Cpu}

def authState (base : Val) (s : Cpu) (n : Val) :=
  let t := flagState base s
  if s.regs.r15 = 2#64 then handshakeState base t n else t

def authTrace (base : Val) (s : Cpu) (n : Val) :=
  if s.regs.r15 = 2#64 then
    flagTrace base s ++ handshakeTrace base (flagState base s) n
  else flagTrace base s

def authSite : Option Val → Site
  | some _ => 25
  | none => 146

theorem auth_path (rel : Relocations base p calls) (start : Cursor base calls 14 s)
    {n : Val} (canon : ∀ i, canonical (sitePC base i) = true)
    (loaded : s.regs.r15 = 2#64 → s.mem.readSize .q (s.regs.rbx+216#64) = n) :
    Path base s (authTrace base s n) (authState base s n) ∧
    Cursor base calls (authSite (authWord (s.regs.r15) n)) (authState base s n) := by
  let t := flagState base s
  obtain ⟨prefixRun,cursor⟩ := flag_path rel start canon
  by_cases hs : s.regs.r15 = 2#64
  · have site : flagSite (s.regs.r15) = 21 := by rw [hs]; rfl
    rw [site] at cursor
    obtain ⟨_,_,header,_,mem⟩ := flag_result base s
    have count : t.mem.readSize .q (t.regs.rbx+216#64) = n := by
      unfold t
      rw [mem,header,loaded hs]
    obtain ⟨body,finish⟩ := handshake_path rel cursor canon count
    have dst : authSite (authWord (s.regs.r15) n) = if 300#64 < n then 146 else 25 := by
      rw [hs,auth_handshake]
      split <;> rfl
    simp only [authTrace,authState,if_pos hs,dst]
    exact ⟨prefixRun.append body,finish⟩
  · have dst : authSite (authWord (s.regs.r15) n) = flagSite (s.regs.r15) := by
      rw [auth_other hs,flagSite,if_pos hs]
      split <;> first | rfl | split <;> rfl
    simp only [authTrace,authState,if_neg hs,dst]
    exact ⟨prefixRun,cursor⟩

theorem auth_value (base : Val) (s : Cpu) (n : Val) (initial : s.regs.rcx = 32#64)
    {len : Val} (accepted : authWord (s.regs.r15) n = some len) :
    (authState base s n).regs.rcx = len := by
  by_cases hs : s.regs.r15 = 2#64
  · rw [hs,auth_handshake] at accepted
    split at accepted
    · contradiction
    · rename_i small
      simp only [authState,if_pos hs]
      rw [(handshake_result base (flagState base s) n).1,if_neg small]
      exact Option.some.inj accepted
  · rw [auth_other hs] at accepted
    simp only [authState,if_neg hs]
    rw [(flag_result base s).2.1,initial]
    split at accepted
    · rename_i zero
      rw [if_pos zero]
      exact Option.some.inj accepted
    · rename_i nz
      rw [if_neg nz]
      split at accepted
      · exact Option.some.inj accepted
      · contradiction

theorem auth_preserves (base : Val) (s : Cpu) (n : Val) :
    let t := authState base s n
    t.mem = s.mem ∧ t.regs.rsp = s.regs.rsp ∧
    t.regs.rbx = s.regs.rbx ∧
    t.regs.rbp = s.regs.rbp ∧
    t.regs.r12 = s.regs.r12 ∧
    t.regs.r13 = s.regs.r13 ∧
    t.regs.r14 = s.regs.r14 ∧
    t.regs.r15 = s.regs.r15 := by
  dsimp only [authState,flagState,handshakeState]
  repeat' first | exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | split

end Discv5.PacketEncode.X86_64
