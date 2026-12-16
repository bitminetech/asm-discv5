import Proofs.Discv5PacketEncodeARM64Handshake
import Models.Discv5PacketEncodeCheck

namespace Discv5.PacketEncode.ARM64
open Arm64

set_option maxRecDepth 28000
set_option maxHeartbeats 3000000

variable {base : Addr} {p : Children} {calls : CallWords} {s : State}

def authState (base : Addr) (s : State) (n : Addr) :=
  let t := flagState base s
  if s.readReg64 (.gpr 24) = 2#64 then handshakeState base t n else t

def authTrace (base : Addr) (s : State) (n : Addr) :=
  if s.readReg64 (.gpr 24) = 2#64 then
    flagTrace base s ++ handshakeTrace base (flagState base s) n
  else flagTrace base s

def authSite : Option Addr → Site
  | some _ => 27
  | none => 148

theorem auth_path (rel : Relocations base p calls) (start : Cursor base calls 16 s)
    {n : Addr} (readable : s.readReg64 (.gpr 24) = 2#64 → s.mem.canRead (s.readReg64 (.gpr 19)+216#64) 8 = true)
    (loaded : s.readReg64 (.gpr 24) = 2#64 → s.mem.read64 (s.readReg64 (.gpr 19)+216#64) = n) :
    Path base calls s (authTrace base s n) (authState base s n) ∧
    Cursor base calls (authSite (authWord (s.readReg64 (.gpr 24)) n)) (authState base s n) := by
  let t := flagState base s
  obtain ⟨prefixRun,cursor⟩ := flag_path rel start
  by_cases hs : s.readReg64 (.gpr 24) = 2#64
  · have site : flagSite (s.readReg64 (.gpr 24)) = 23 := by rw [hs]; rfl
    rw [site] at cursor
    obtain ⟨_,_,header,_,mem⟩ := flag_result base s
    have count : t.mem.read64 (t.readReg64 (.gpr 19)+216#64) = n := by
      unfold t
      rw [mem,header,loaded hs]
    have grant : t.mem.canRead (t.readReg64 (.gpr 19)+216#64) 8 = true := by
      unfold t
      rw [mem,header,readable hs]
    obtain ⟨body,finish⟩ := handshake_path rel cursor grant count
    have dst : authSite (authWord (s.readReg64 (.gpr 24)) n) = if 300#64 < n then 148 else 27 := by
      rw [hs,auth_handshake]
      split <;> rfl
    simp only [authTrace,authState,if_pos hs,dst]
    exact ⟨prefixRun.append body,finish⟩
  · have dst : authSite (authWord (s.readReg64 (.gpr 24)) n) = flagSite (s.readReg64 (.gpr 24)) := by
      rw [auth_other hs,flagSite,if_pos hs]
      split <;> first | rfl | split <;> rfl
    simp only [authTrace,authState,if_neg hs,dst]
    exact ⟨prefixRun,cursor⟩

theorem auth_value (base : Addr) (s : State) (n : Addr) (initial : s.readReg64 (.gpr 9) = 32#64)
    {len : Addr} (accepted : authWord (s.readReg64 (.gpr 24)) n = some len) :
    (authState base s n).readReg64 (.gpr 9) = len := by
  by_cases hs : s.readReg64 (.gpr 24) = 2#64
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

theorem auth_preserves (base : Addr) (s : State) (n : Addr) :
    let t := authState base s n
    t.mem = s.mem ∧ t.sp = s.sp ∧ t.readReg64 .x0 = s.readReg64 .x0 ∧
    t.readReg64 (.gpr 19) = s.readReg64 (.gpr 19) ∧
    t.readReg64 (.gpr 20) = s.readReg64 (.gpr 20) ∧
    t.readReg64 (.gpr 21) = s.readReg64 (.gpr 21) ∧
    t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22) ∧
    t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) ∧
    t.readReg64 (.gpr 24) = s.readReg64 (.gpr 24) := by
  dsimp only [authState,flagState,handshakeState]
  repeat' first | exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | split

end Discv5.PacketEncode.ARM64
