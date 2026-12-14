import ImportedProofs.Discv5ChallengeNew.RISCV64.VirtualLocal
import ImportedProofs.Discv5ChallengeNew.RISCV64.ScopedPrefix

namespace Discv5.ChallengeNew.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.LogDistance.RISCV64 (Site)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Reseed.RISCV64
  (TranslatedMemory VirtualState SamePermission PeerPlatform PeerWrite NativeEffects
    applyPeer applyPeer_sys applyPeer_frame applyPeer_view frame_widen fetchGranules step_keeps_permissions)

inductive LocalPath (base : Addr) : CPU → List instruction → List Access → CPU → Prop where
  | done : LocalPath base s [] [] s
  | scalar {s out : CPU} {site : Site} {op : Op} {code : List instruction} {obs : List Access} :
      LocalSite base s site → scalarOp site.instr = some op → validOperands op = true →
      (∀ a ∈ op.accesses s, a.permitted s.mem = true) →
      LocalPath base ((⟨op, site.encoding.width⟩ : Instruction).step s) code obs out →
      LocalPath base s (site.instr :: code)
        (fetchGranules s.pc site.encoding.width ++ op.accesses s ++ obs) out
  | pcRelative {s out : CPU} {site : Site} {imm : BitVec 20} {rd : Reg}
      {code : List instruction} {obs : List Access} :
      LocalSite base s site → site.instr = .UTYPE (imm, .Regidx rd, .AUIPC) →
      LocalPath base ((s.advance site.encoding.width).put rd (s.pc + (imm ++ 0#12).signExtend 64))
        code obs out →
      LocalPath base s (site.instr :: code) (fetchGranules s.pc site.encoding.width ++ obs) out

theorem LocalPath.append {base : Addr} {s u t : CPU} {code more obs additional}
    (first : LocalPath base s code obs u) (last : LocalPath base u more additional t) :
    LocalPath base s (code ++ more) (obs ++ additional) t := by
  induction first with
  | done => exact last
  | scalar loc projection valid access _ ih =>
    simpa only [List.cons_append, List.append_assoc] using
      LocalPath.scalar loc projection valid access (ih last)
  | pcRelative loc opcode _ ih =>
    simpa only [List.cons_append, List.append_assoc] using LocalPath.pcRelative loc opcode (ih last)

theorem LocalPath.schedule {base : Addr} {s result initial : CPU} {code obs}
    (path : LocalPath base s code obs result) {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {m entered : RegisterMachine} (platform : PeerPlatform layout ordinary entered initial)
    (view : VirtualState layout m s) (system : SystemRegistersAgree entered m)
    (permission : SamePermission initial s) (metadata : RAMFrame ordinary entered m)
    {stop : Addr} (continuing : ∀ site ∈ sites, base + BitVec.ofNat 64 site.offset ≠ stop)
    (peers : List (Option (PeerWrite layout ordinary))) (ticks : peers.length = code.length) :
    ∃ final, ScopedPrefix layout ordinary stop m peers code final ∧ VirtualState layout final result ∧
      SystemRegistersAgree m final ∧ RAMFrame ordinary m final ∧ NativeEffects m final := by
  induction path generalizing m peers with
  | done =>
    cases peers with
    | nil => exact ⟨m, .done _, view, fun _ _ => rfl, RAMFrame.refl _ _, .refl _⟩
    | cons => simp at ticks
  | @scalar s result site op code obs location projection valid rights tail ih =>
    cases peers with
    | nil => simp at ticks
    | cons peer peers =>
      let advanced := applyPeer m peer
      have stable := applyPeer_sys m peer
      have outside := applyPeer_frame m peer
      have logical := applyPeer_view view peer
      have matching := system.trans stable
      obtain ⟨fetch, data⟩ := platform.ram advanced s matching permission (metadata.trans outside) logical
      obtain ⟨mid, ran, agrees, unchanged, frame, effects⟩ :=
        retire_local location projection valid rights logical (platform.native advanced matching) fetch
          (platform.native _ (matching.trans (SystemRegistersAgree.setNextPC advanced _))) (data _)
      have writes := frame_widen frame platform.ownsOrdinary
      obtain ⟨out, next, finalView, finalRegs, finalFrame, finalEffects⟩ := ih agrees (matching.trans unchanged)
        (fun a => (permission a).trans (step_keeps_permissions _ _ a))
        ((metadata.trans outside).trans writes) peers (by simpa using ticks)
      have live : m.regs.get? .PC ≠ some stop := by
        rw [view.regs.pc, location.atPC]
        exact fun exhausted => continuing _ location.member (Option.some.inj exhausted)
      exact ⟨out, .retire live ran frame next, finalView, (stable.trans unchanged).trans finalRegs,
        (outside.trans writes).trans finalFrame, ((peer_native_effects _ _).trans effects).trans finalEffects⟩
  | @pcRelative s result site imm rd code obs location opcode tail ih =>
    cases peers with
    | nil => simp at ticks
    | cons peer peers =>
      let advanced := applyPeer m peer
      have stable := applyPeer_sys m peer
      have outside := applyPeer_frame m peer
      have logical := applyPeer_view view peer
      have matching := system.trans stable
      obtain ⟨fetch, _⟩ := platform.ram advanced s matching permission (metadata.trans outside) logical
      obtain ⟨mid, ran, agrees, unchanged, _, frame, effects⟩ :=
        retire_auipc location opcode logical (platform.native advanced matching) fetch
      have writes := frame_widen frame platform.ownsOrdinary
      obtain ⟨out, next, finalView, finalRegs, finalFrame, finalEffects⟩ := ih agrees (matching.trans unchanged)
        permission ((metadata.trans outside).trans writes) peers (by simpa using ticks)
      have live : m.regs.get? .PC ≠ some stop := by
        rw [view.regs.pc, location.atPC]
        exact fun exhausted => continuing _ location.member (Option.some.inj exhausted)
      exact ⟨out, .retire live ran frame next, finalView, (stable.trans unchanged).trans finalRegs,
        (outside.trans writes).trans finalFrame, ((peer_native_effects _ _).trans effects).trans finalEffects⟩

end Discv5.ChallengeNew.RISCV64
