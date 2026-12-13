import ImportedProofs.Secp256k1PointMul.RISCV64.Round
import ImportedProofs.Secp256k1PointMul.RISCV64.Initialize
import ImportedProofs.Secp256k1PointMul.RISCV64.Exit
import ImportedProofs.Secp256k1PointAdd.RISCV64.Public
import ImportedProofs.Secp256k1PointDouble.RISCV64.Public

namespace Discv5.Imported.Secp256k1PointMul.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.X25519.Invert.RISCV64 (Op execute observations)
open Crypto.Poly1305.RISCV64 (PublicFlow)
open Secp256k1PointDouble.RISCV64 (observations_map)

set_option maxRecDepth 16000

structure SamePublic (s t : CPU) : Prop where
  stack : s.reg 2 = t.reg 2
  destination : s.reg 10 = t.reg 10
  scalar : s.reg 11 = t.reg 11
  source : s.reg 12 = t.reg 12
  returnAddr : s.reg 1 = t.reg 1

private def coreOp : Op → Crypto.AES128CTR.RISCV64.Op
  | .core op => op
  | .shiftRight .. => Crypto.AES128CTR.RISCV64.aesCall 0

private theorem all_core_public {program : List Op} {regs : List Reg} {s t : CPU}
    (shape : (program.map coreOp).map Op.core = program)
    (check : (Crypto.AES128CTR.RISCV64.publicPath (program.map coreOp) regs).isSome = true)
    (same : PublicFlow regs s t) :
    observations program s = observations program t := by
  have traces (u : CPU) : observations program u =
      Crypto.AES128CTR.RISCV64.observations (program.map coreOp) u :=
    (congrArg (observations · u) shape).symm.trans (observations_map _ _)
  rw [traces s, traces t]
  cases path : Crypto.AES128CTR.RISCV64.publicPath (program.map coreOp) regs with
  | none => simp [path] at check
  | some after => exact (Crypto.AES128CTR.RISCV64.public_path path same).1

private def preludeCode : List Op :=
  ((spillCode ++ entrySetup) ++ captureCode)

private def seedCode : List Op :=
  ((zeroCode 0 ++ oneCode) ++ zeroCode 64) ++ startCounter

private theorem entry_observations (s : CPU) :
    entryEvents s = observations (preludeCode ++ seedCode) s := by
  rw [observations_append]
  unfold entryEvents preludeEvents seedEvents preludeCode seedCode
  simp only [observations_append, execute_append, capturedAt, openedAt, seededX, seededY, seededZ]

set_option maxHeartbeats 2000000 in
theorem entry_public {base : Addr} {a b : Invocation base} (agreed : SamePublic a.cpu b.cpu) :
    entryEvents a.cpu = entryEvents b.cpu := by
  rw [entry_observations, entry_observations]
  apply all_core_public (regs := [2,10,11,12]) (by decide +kernel) (by decide +kernel)
  refine ⟨a.pc.trans b.pc.symm, ?_⟩
  intro r h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  exacts [agreed.stack,agreed.destination,agreed.scalar,agreed.source]

private theorem double_front_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2) :
    observations doubleFront s = observations doubleFront t := by
  apply all_core_public (regs := [2]) (by decide +kernel) (by decide +kernel)
  refine ⟨pc, ?_⟩
  intro r h
  rw [List.mem_singleton.mp h]
  exact sp

private theorem add_front_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2) :
    observations addFront s = observations addFront t := by
  apply all_core_public (regs := [2]) (by decide +kernel) (by decide +kernel)
  refine ⟨pc, ?_⟩
  intro r h
  rw [List.mem_singleton.mp h]
  exact sp

private theorem latch_public {s t : CPU} (pc : s.pc = t.pc) (idx : s.reg 19 = t.reg 19) :
    observations roundLatchCode s = observations roundLatchCode t := by
  apply all_core_public (regs := [19]) (by decide +kernel) (by decide +kernel)
  refine ⟨pc, ?_⟩
  intro r h
  rw [List.mem_singleton.mp h]
  exact idx

private theorem double_public {base : Addr} {a b : Invocation base} {s t : CPU}
    (left : DoubleReady a s) (right : DoubleReady b t) (core : coreSP a.cpu = coreSP b.cpu) :
    Secp256k1PointDouble.RISCV64.trace (doubleInvocation left).cpu =
      Secp256k1PointDouble.RISCV64.trace (doubleInvocation right).cpu := by
  have slot : (localRegion a.cpu .accumulator).base = (localRegion b.cpu .accumulator).base := by
    rw [accumulator_base, accumulator_base, core]
  have agree : Secp256k1PointDouble.RISCV64.SamePublic (doubleInvocation left).cpu (doubleInvocation right).cpu :=
    ⟨left.pc.trans right.pc.symm, left.stack.trans (core.trans right.stack.symm),
      left.source.trans (slot.trans right.source.symm), left.output.trans (slot.trans right.output.symm),
      left.link.trans right.link.symm⟩
  exact Secp256k1PointDouble.RISCV64.public_trace agree

private theorem add_public {base : Addr} {a b : Invocation base} {s t : CPU}
    (left : AddReady a s) (right : AddReady b t) (core : coreSP a.cpu = coreSP b.cpu) :
    Secp256k1PointAdd.RISCV64.trace (addInvocation left).cpu =
      Secp256k1PointAdd.RISCV64.trace (addInvocation right).cpu := by
  have slot (which : Local) : (localRegion a.cpu which).base = (localRegion b.cpu which).base := by
    rw [local_base, local_base, core]
  have agree : Secp256k1PointAdd.RISCV64.SamePublic (addInvocation left).cpu (addInvocation right).cpu :=
    ⟨left.pc.trans right.pc.symm, left.stack.trans (core.trans right.stack.symm),
      left.first.trans ((slot _).trans right.first.symm), left.second.trans ((slot _).trans right.second.symm),
      left.output.trans ((slot _).trans right.output.symm), left.link.trans right.link.symm⟩
  exact Secp256k1PointAdd.RISCV64.public_trace agree

attribute [local irreducible] observations pickedAt pickedEvents in
theorem RoundTrace.public {base : Addr} {a b : Invocation base} {s t : CPU} {i : Fin 256}
    {left right : List (List Access)} (x : RoundTrace a s i left) (y : RoundTrace b t i right)
    (aState : RoundState a s (i.val+1)) (bState : RoundState b t (i.val+1))
    (agree : SamePublic a.cpu b.cpu) : left = right := by
  obtain ⟨d,a',rd,ra,dp,ds,ap,idx,sc,masked,msp,pp,pi,e⟩ := x.path
  obtain ⟨d',b',rd',ra',dp',ds',ap',idx',sc',masked',msp',pp',pi',e'⟩ := y.path
  have core : coreSP a.cpu = coreSP b.cpu := by unfold coreSP; rw [agree.stack]
  have fd := double_front_public (aState.pc.trans bState.pc.symm)
    (aState.stack.trans (core.trans bState.stack.symm))
  have da := double_public rd rd' core
  have fa := add_front_public (dp.trans dp'.symm) (ds.trans (core.trans ds'.symm))
  have aa := add_public ra ra' core
  have ma := mask_public i (ap.trans ap'.symm) (sc.trans (agree.scalar.trans sc'.symm)) idx idx'
  have sa := selection_public masked masked' (msp.trans (core.trans msp'.symm)) 12 (by decide)
  have la := latch_public (pp.trans pp'.symm) (pi.trans pi'.symm)
  exact e.trans ((congrArg₂ List.append (congrArg₂ List.append (congrArg₂ List.append
    (congrArg₂ List.append (congrArg₂ List.append (congrArg₂ List.append fd da) fa) aa) ma) sa) la).trans e'.symm)

private theorem exit_checked_shape :
    ((publish ++ unwind).map coreOp).map Op.core = publish ++ unwind := by decide +kernel

private theorem exit_core_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2)
    (dst : s.reg 9 = t.reg 9) : observations (publish ++ unwind) s = observations (publish ++ unwind) t := by
  let ops := (publish ++ unwind).map coreOp
  let earlier := ops.take (ops.length - 1)
  let ret := coreOp (Crypto.X25519.Invert.RISCV64.scalar .ret 2)
  have shape : ops = earlier ++ [ret] := by decide +kernel
  have check : (Crypto.AES128CTR.RISCV64.publicPath earlier [2,9]).isSome = true := by decide +kernel
  calc
    _ = Crypto.AES128CTR.RISCV64.observations ops s :=
      (congrArg (observations · s) exit_checked_shape).symm.trans (observations_map _ _)
    _ = Crypto.AES128CTR.RISCV64.observations ops t := by
      rw [shape]
      refine Crypto.AES128CTR.RISCV64.public_final_fetch check ⟨pc, ?_⟩ (fun _ => rfl)
      intro r member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      exacts [sp,dst]
    _ = _ := (observations_map _ _).symm.trans (congrArg (observations · t) exit_checked_shape)

theorem exit_public {base : Addr} {a b : Invocation base} {s t : CPU}
    (left : RoundState a s 0) (right : RoundState b t 0) (agree : SamePublic a.cpu b.cpu) :
    exitEvents s = exitEvents t := by
  have core : coreSP a.cpu = coreSP b.cpu := by unfold coreSP; rw [agree.stack]
  have path := exit_core_public (left.pc.trans right.pc.symm) (left.stack.trans (core.trans right.stack.symm))
    (left.output.trans (agree.destination.trans right.output.symm))
  simpa only [exitEvents, observations_append, publishedAt] using path

end Discv5.Imported.Secp256k1PointMul.RISCV64
