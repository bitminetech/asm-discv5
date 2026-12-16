import Proofs.Discv5PacketEncodeRISCV64Handshake
import Models.Discv5PacketEncodeCheck

namespace Discv5.PacketEncode.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site)
open Discv5.Bucket.RISCV64 (Placement view)

set_option maxRecDepth 30000
set_option maxHeartbeats 2800000

variable {linked : LinkedImage} {p : Placement} {base stop : Address} {s : Machine}

def authState (linked : LinkedImage) (base : Address) (s : Machine) (flag n : Address) :=
  let t := flagState linked base s flag
  if flag = 2#64 then handshakeState t base n else t

def authTrace (linked : LinkedImage) (base : Address) (s : Machine) (flag n : Address) :=
  if flag = 2#64 then
    flagTrace linked base s flag ++ handshakeTrace linked (flagState linked base s flag) base n
  else flagTrace linked base s flag

def authSite : Option Address → SiteIndex
  | some _ => 33
  | none => 158

theorem auth_path (region : RouteReady linked p s base stop) {head flag n : Address}
    (pc : s.regs.get? .PC = some (sitePC linked base 23))
    (code : s.regs.get? .x22 = some flag)
    (header : s.regs.get? .x9 = some head)
    (readable : flag = 2#64 → ∀ t, Routing s t → WordRead p t (head+216#64))
    (loaded : flag = 2#64 → mappedBytes (view p s) (head+216#64) 8 = n) :
    let t := authState linked base s flag n
    BodyReplay linked base stop s (authTrace linked base s flag n) t ∧
    t.regs.get? .PC = some (sitePC linked base (authSite (authWord flag n))) ∧ Routing s t := by
  let t := flagState linked base s flag
  obtain ⟨prefixRun,cursor,prior⟩ := flag_path region pc code
  by_cases hs : flag = 2#64
  · have site : flagSite flag = 29 := by rw [hs]; rfl
    rw [site] at cursor
    have count : mappedBytes (view p t) (head+216#64) 8 = n := by
      have same : view p t = view p s := by unfold view t; rw [prior.memory]
      rw [same,loaded hs]
    obtain ⟨body,finish,last⟩ := handshake_path region prior cursor
      ((prior.keeps .x9 (by decide)).trans header) (readable hs) count
    have dst : authSite (authWord flag n) = if 300#64 < n then 158 else 33 := by
      rw [hs,auth_handshake]
      split <;> rfl
    simp only [authTrace,authState,if_pos hs,dst]
    exact ⟨prefixRun.append body,finish,last⟩
  · have dst : authSite (authWord flag n) = flagSite flag := by
      rw [auth_other hs,flagSite,if_pos hs]
      split <;> first | rfl | split <;> rfl
    simp only [authTrace,authState,if_neg hs,dst]
    exact ⟨prefixRun,cursor,prior⟩

theorem auth_value (linked : LinkedImage) (base : Address) (s : Machine) (flag n : Address)
    (initial : s.regs.get? .x5 = some 32#64) {len : Address} (accepted : authWord flag n = some len) :
    (authState linked base s flag n).regs.get? .x5 = some len := by
  by_cases hs : flag = 2#64
  · rw [hs,auth_handshake] at accepted
    split at accepted
    · contradiction
    · rename_i small
      simp only [authState,if_pos hs]
      rw [(handshake_result (flagState linked base s flag) base n).1,if_neg small]
      exact accepted
  · rw [auth_other hs] at accepted
    simp only [authState,if_neg hs]
    rw [(flag_result linked base s flag).1,initial]
    split at accepted
    · rename_i zero
      rw [if_pos zero]
      exact accepted
    · rename_i nz
      rw [if_neg nz]
      split at accepted
      · exact accepted
      · contradiction

end Discv5.PacketEncode.RISCV64
