import ImportedProofs.Secp256k1Sign.LinuxMacRetired

namespace Discv5.IDSign.RISCV64.Linux
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.HMACSHA256.RISCV64
open Crypto.ARM64.Imported (read8_of_cell)
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)
set_option maxRecDepth 60000
set_option maxHeartbeats 5200000

variable {base : Addr} {layout : TranslatedMemory} {ordinary : Addr → Prop}

inductive MacTrace (base : Addr) (layout : TranslatedMemory) (ordinary : Addr → Prop) :
    RegisterMachine → List (Option (PeerWrite layout ordinary)) →
    List (List Access) → List instruction → RegisterMachine → Prop where
  | nil (m) : MacTrace base layout ordinary m [] [] [] m
  | cons {before next final peer peers ast asts e events} {s t : CPU}
      (view : VirtualState layout (applyPeer before peer) s)
      (authority : FetchAuthority layout (applyPeer before peer) s)
      (projected : MacRetired base s e t ast)
      (retired : stepScalar.run (applyPeer before peer) = .ok (some ast) next)
      (after : VirtualState layout next t)
      (frame : RAMFrame layout.owned (applyPeer before peer) next)
      (effects : NativeEffects (applyPeer before peer) next)
      (tail : MacTrace base layout ordinary next peers events asts final) :
      MacTrace base layout ordinary before (peer :: peers) (e :: events) (ast :: asts) final

theorem MacTrace.path {m out : RegisterMachine} {peers events asts}
    (h : MacTrace base layout ordinary m peers events asts out) :
    PeerLocalPath layout ordinary m peers asts out := by
  induction h with
  | nil => exact .nil _
  | cons _ _ _ retired _ frame _ _ ih => exact .cons retired frame ih

theorem retire_mac {P : Addr → Prop} {s out initial : CPU}
    {events : List (List Access)} {m entered : RegisterMachine} {tick : Nat} {schedule : MemorySchedule P}
    (run : ScheduledExecution base schedule tick s events out)
    (code : EntrySailText base s)
    (fits : (callerImage (shaAddress base)).Valid) (aligned : (shaAddress base).toNat % 8 = 0)
    (sha : ∀ q, (callerImage (shaAddress base)).Contains q → P q)
    (locals : ∀ q, hmacSailPaddedText base q → P q)
    (fetches : ∀ e ∈ events, ∀ p n, Access.fetch p n ∈ e →
      ∀ j < n, linkedCode base (p + BitVec.ofNat 64 j))
    (scheduleRights : ∀ n q, SamePermission q (q.write (schedule.advance n q)))
    (seen : ∀ a, layout.observed a → P a)
    (platform : PeerPlatform layout ordinary entered initial)
    (view : VirtualState layout m s) (system : SystemRegistersAgree entered m)
    (rights : SamePermission initial s) (metadata : RAMFrame ordinary entered m)
    (peers : List (Option (PeerWrite layout ordinary))) (ticks : peers.length = events.length) :
    ∃ final asts, MacTrace base layout ordinary m peers events asts final ∧
      VirtualState layout final out ∧ SystemRegistersAgree m final ∧ RAMFrame ordinary m final ∧
      SamePermission initial out := by
  induction run generalizing m peers with
  | nil =>
    cases peers with
    | nil => exact ⟨m, [], .nil _, view, fun _ _ => rfl, RAMFrame.refl _ _, rights⟩
    | cons => simp at ticks
  | @cons tick s next out event events head tail ih =>
    cases peers with
    | nil => simp at ticks
    | cons peer remaining =>
      let c := s.write (schedule.advance tick s)
      let resumed := applyPeer m peer
      have stable := applyPeer_sys m peer
      have kept := applyPeer_frame m peer
      have projected := applyPeer_view view peer
      have updated : VirtualState layout resumed c := by
        refine ⟨⟨projected.regs.pc, projected.regs.gprs⟩, ?_⟩
        intro a observed
        exact (projected.ram a observed).trans
          (read8_of_cell a (schedule.preserves tick s a (seen a observed)))
      have liveCode := resume_text code fits schedule sha locals tick
      have cRights : SamePermission initial c := fun p => (rights p).trans (scheduleRights tick s p)
      obtain ⟨fetch, data⟩ := platform.ram resumed c
        (system.trans stable) cRights (metadata.trans kept) updated
      obtain ⟨ast, machine, op, ran, nextView, nextSystem, nextFrame, effects⟩ :=
        mac_retired head liveCode fits aligned (fetches _ List.mem_cons_self)
          updated (platform.native _ (system.trans stable))
          (fun _ => platform.native _ ((system.trans stable).trans (SystemRegistersAgree.setNextPC resumed _)))
          fetch data
      have ordinaryFrame := frame_widen nextFrame platform.ownsOrdinary
      have nextRights : SamePermission initial next :=
        fun p => (cRights p).trans (head.perm p).symm
      obtain ⟨final,asts,executed,after,finalSystem,finalFrame,finalRights⟩ :=
        ih (liveCode.step head) (fun e h => fetches e (List.mem_cons_of_mem _ h))
          nextView ((system.trans stable).trans nextSystem)
          nextRights ((metadata.trans kept).trans ordinaryFrame) remaining (by simpa using ticks)
      exact ⟨final, ast :: asts, .cons updated fetch op ran nextView nextFrame effects executed,
        after, (stable.trans nextSystem).trans finalSystem,
        (kept.trans ordinaryFrame).trans finalFrame, finalRights⟩

end Discv5.IDSign.RISCV64.Linux
