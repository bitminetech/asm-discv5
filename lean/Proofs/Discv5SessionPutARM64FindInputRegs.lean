import Proofs.Discv5SessionPutARM64Calls
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

theorem find_replay_input_regs {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (15 : Site)) (outside : s.pc ≠ stop)
    (entry : Discv5.SessionFind.ARM64.Entry
      ((s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-236#64))))
    (savedContext :
      ((s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-236#64))).readReg64 (.gpr 28)+8#64 =
      Discv5.SessionFind.ARM64.context ((s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-236#64))))
    (separate : ∀ (i : Site) (j : Nat), j < 4 →
      ¬(Discv5.SessionFind.ARM64.stack
        ((s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-236#64)))).Contains
          (sitePC base i + BitVec.ofNat 64 j))
    (stops : ∀ i : Site, 16 ≤ i.val → i.val ≤ 34 → sitePC base i ≠ stop)
    (copyStops : ∀ i : Site, 35 ≤ i.val → i.val ≤ 37 → sitePC base i ≠ stop)
    (calleeStop : ¬ Discv5.SessionFind.ARM64.CodeRegion
      ((s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-236#64))) stop) :
    let linked := (s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-236#64))
    ∃ events u, Replay base stop s events u ∧ u.pc = sitePC base (38 : Site) ∧
      u.readReg64 .x0 = scanSlot (Discv5.SessionFind.ARM64.table linked)
        (selected (Discv5.SessionFind.ARM64.slotData linked)
          (Discv5.SessionFind.ARM64.request linked) (Discv5.SessionFind.ARM64.endpointBytes linked)) ∧
      u.readReg64 .x2 = 32#64 ∧ u.readReg64 .x1 = linked.readReg64 (.gpr 19) ∧
      ImageLoaded base u.mem ∧ u.status = .Running ∧
      u.readReg64 (.gpr 23) = scanSlot (Discv5.SessionFind.ARM64.table linked)
        (selected (Discv5.SessionFind.ARM64.slotData linked)
          (Discv5.SessionFind.ARM64.request linked) (Discv5.SessionFind.ARM64.endpointBytes linked)) ∧
      u.readReg64 (.gpr 20) = linked.readReg64 (.gpr 20) ∧
      (∀ a, ¬(Discv5.SessionFind.ARM64.stack linked).Contains a → u.mem.cells a = s.mem.cells a) ∧
      (∀ a, u.mem.perm a = s.mem.perm a) ∧ u.sp = s.sp ∧
      (∀ r : BitVec 5, (r = 21 ∨ r = 22 ∨ r = 28) → u.readReg64 (.gpr r) = s.readReg64 (.gpr r)) := by
  dsimp only
  let linked := (s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-236#64))
  obtain ⟨t,trace,events,u,branch,done,run,upc,chosen,umem,ustatus,usp,kept⟩ :=
    find_call_and_exact_selection loaded running pc outside entry savedContext separate stops
  obtain ⟨inner, lifted⟩ := lift_find done.1 (find_trace_outside entry done calleeStop)
  have linkedLoaded : ImageLoaded base linked.mem := loaded
  have image := find_preserves_caller_image linkedLoaded entry done separate
  have uimage : ImageLoaded base u.mem := umem ▸ image
  have urun : u.status = .Running := ustatus.trans done.2.2
  obtain ⟨tail,v,prep,vpc,x0,x1,x2,vmem,vsp,vstatus,prepKept⟩ := prepare_first_copy uimage urun upc copyStops
  have abi := ARM64.discv5_session_find.equal.abi linked t trace entry done
  have source : u.readReg64 (.gpr 19) = linked.readReg64 (.gpr 19) :=
    (kept 19 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (abi.2.2.2 19 (by decide))
  have endpoint : u.readReg64 (.gpr 20) = linked.readReg64 (.gpr 20) :=
    (kept 20 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (abi.2.2.2 20 (by decide))
  have safety := ARM64.discv5_session_find.equal.memorySafety linked t trace entry done
  refine ⟨_,v,Replay.append (Replay.append (Replay.append branch lifted) run) prep,
    vpc,x0.trans chosen,x2,x1.trans source,vmem ▸ uimage,vstatus.trans urun,
    (prepKept 23 (by decide) (by decide) (by decide)).trans chosen,
    (prepKept 20 (by decide) (by decide) (by decide)).trans endpoint, ?_, ?_, ?_, ?_⟩
  · intro a apart; rw [vmem, umem]; simpa [linked,State.setPC,State.writeReg64] using safety.2.1 a apart
  · intro a; rw [vmem, umem]; simpa [linked,State.setPC,State.writeReg64] using safety.2.2 a
  · simpa [linked,State.setPC,State.writeReg64] using vsp.trans (usp.trans abi.2.1)
  · intro r hr
    rcases hr with rfl | rfl | rfl
    · have h1 := prepKept 21 (by decide) (by decide) (by decide)
      have h2 := kept 21 (by decide) (by decide) (by decide) (by decide) (by decide)
      have h3 := abi.2.2.2 21 (by decide)
      simpa [linked,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using h1.trans (h2.trans h3)
    · have h1 := prepKept 22 (by decide) (by decide) (by decide)
      have h2 := kept 22 (by decide) (by decide) (by decide) (by decide) (by decide)
      have h3 := abi.2.2.2 22 (by decide)
      simpa [linked,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using h1.trans (h2.trans h3)
    · have h1 := prepKept 28 (by decide) (by decide) (by decide)
      have h2 := kept 28 (by decide) (by decide) (by decide) (by decide) (by decide)
      have h3 := abi.2.2.2 28 (by decide)
      simpa [linked,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using h1.trans (h2.trans h3)
end Discv5.SessionPut.ARM64
