import ImportedProofs.Secp256k1Sign.StepFixedRISCV64
import ImportedProofs.Secp256k1Sign.StepDrainRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Zero.ARM64 (Within)
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : CPU}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Discv5.LogDistance.RISCV64 (Site)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word}

open Discv5.Init.RISCV64 (Globals)
variable {u v z y : CPU}

open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState projected_reg)
open Discv5.RecordChange.RISCV64 (projection WrapperReturnABI)
open Discv5.PacketEncode.RISCV64 (fixedRegs)
variable {buf : OnDatagram.Buffers} {c : Command} {m out : RegisterMachine}

theorem projected_fixed {layout : TranslatedMemory} (mapped : VirtualState layout m s)
    (fixed : fixedRegs out = fixedRegs m) : Globals s (projection layout out s) := by
  intro r hr
  have eq : readGpr out r = readGpr m r := by
    rcases hr with rfl | rfl
    · exact congrArg (Option.map id) (congrArg Prod.fst fixed)
    · exact congrArg (Option.map id) (congrArg Prod.snd fixed)
  unfold projection
  rw [projected_reg,eq,mapped.regs.gprs r]
  rfl

theorem wrapper_fixed (h : WrapperReturnABI s t) : Globals s t := by
  intro r hr
  rcases hr with rfl | rfl
  · exact h.gp
  · exact h.tp

theorem PacketRun.globals {input} (h : PacketRun l base buf s m input t) : Globals s t := by
  obtain ⟨_,_,a,_,_,_,start,z,_,done,rfl⟩ := h
  have ret : WrapperReturnABI a.runtime.initial z.final := done.abi.1
  rw [start] at ret
  exact (entry_globals l _ base s).trans (wrapper_fixed ret)

theorem ChangeRun.globals (h : ChangeRun l base buf s m c t) : Globals s t := by
  obtain ⟨_,_,_,_,_,a,_,start,z,done,_,rfl⟩ := h
  have ret : WrapperReturnABI a.cpu _ := done.returns.1.abi
  rw [start] at ret
  exact (entry_globals l _ base s).trans (wrapper_fixed ret)

theorem PeerRun.globals {wire} (h : PeerRun l base buf s m wire t) : Globals s t := by
  obtain ⟨_,_,_,_,_,_,_,_,mapped,_,_,_,out,done,rfl⟩ := h
  have keep := done.abi.1.1
  have fixed : fixedRegs out = fixedRegs m :=
    Prod.ext (keep.registers .x3 (by decide)) (keep.registers .x4 (by decide))
  exact (entry_globals l _ base s).trans (projected_fixed mapped fixed)

theorem QueryRun.globals {target} (h : QueryRun l base buf s m target t) : Globals s t := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,mapped,_,a,_,_,run,_,_,rfl⟩ := h
  have ret := (a.env.complete.2 _ _ run).2.1
  exact (entry_globals l _ base s).trans (projected_fixed mapped ret.fixed)

theorem Called.globals (h : Called l base buf s c t) : Globals s t := by
  obtain ⟨_,_,_,run⟩ := h
  cases c with
  | datagram _ => exact PacketRun.globals run
  | addNode _ => exact PeerRun.globals run
  | lookup _ => exact QueryRun.globals run
  | _ => exact ChangeRun.globals run

variable {root actions : Word}

theorem Crossing.globals {cmd} (h : Crossing l base root work actions s cmd t) : Globals s t := by
  apply (h.test.1.globals.trans h.route.1.globals).trans
  cases h.result with
  | skip => exact fun _ _ => rfl
  | call run back => exact run.globals.trans back.1.globals

theorem Drained.globals {xs} (h : Drained l base root work actions s xs t) : Globals s t := by
  induction h with
  | stop test => exact test.1.globals
  | more one _ ih => exact one.globals.trans ih

end Discv5.Step.RISCV64
