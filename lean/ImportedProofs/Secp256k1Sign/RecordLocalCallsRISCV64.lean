import ImportedProofs.Secp256k1Sign.RecordResidentRISCV64

namespace Discv5.RecordBuild.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Baseline (Region)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)
open Discv5.Copy.RISCV64 (Placement codeRegion)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 42000
set_option maxHeartbeats 3000000

variable {layout : TranslatedMemory} {p : Placement} {l : LinkLayout} {state work : Addr}
    {initial s t : CPU} {entered m u : RegisterMachine} {x : Input} {kind : Envelope}
    {tick : Nat} {plan : Policy layout p}

structure HelperPlatform (layout : TranslatedMemory) (p : Placement) (l : LinkLayout)
    (state work : Addr) (initial : CPU) (entered : RegisterMachine) : Prop where
  os : LoopPlatform layout p l state work initial entered
  images : HelperImages layout l initial
  seen : ObservedWork layout work
  writes : Writable l state initial
  unique : Exclusive layout state 2096
  listExec : ∀ k, p.executable (headBack l k)
  bodyExec : ∀ k, p.executable (bodyBack l k)
  sigExec : p.executable (linkedAddress l + 0xd0)
  pubExec : p.executable (linkedAddress l + 0xf8)
  listRAM : ∀ m, SystemRegistersAgree entered m → RAMFrame p.ordinary entered m →
    RLPHeader.RISCV64.LinuxBoundary (storeLayout p) m
      (RLPHeader.RISCV64.textRegion (headPC l .content)) ⟨work,2112⟩
  bodyRAM : ∀ m, SystemRegistersAgree entered m → RAMFrame p.ordinary entered m →
    Copy.RISCV64.LinuxBoundary p m (codeRegion (copyPC l)) (scratchInput work) (scratchOutput work)
  sigRAM : ∀ m, SystemRegistersAgree entered m → RAMFrame p.ordinary entered m →
    RLPBytes.RISCV64.LinuxBoundary p m (RLPBytes.RISCV64.textRegion (signaturePC l))
      ⟨work+1712,64⟩ ⟨work+1808,304⟩
  pubRAM : ∀ m, SystemRegistersAgree entered m → RAMFrame p.ordinary entered m →
    Copy.RISCV64.LinuxBoundary p m (codeRegion (copyPC l)) ⟨work,2112⟩ ⟨state,2096⟩

structure CallRegisters (m : RegisterMachine) (s : CPU) : Prop where
  dst : m.regs.get? .x10 = some (s.reg 10)
  src : m.regs.get? .x11 = some (s.reg 11)
  len : m.regs.get? .x12 = some (s.reg 12)
  back : m.regs.get? .x1 = some (s.reg 1)
  sp : m.regs.get? .x2 = some (s.reg 2)

theorem Ready.registers (h : Ready layout p l initial entered s m) : CallRegisters m s := by
  constructor
  · have r := h.view.regs.gprs 10
    rw [show readGpr m 10 = (m.regs.get? .x10).map id from rfl,Option.map_id,id_eq] at r
    exact r
  · have r := h.view.regs.gprs 11
    rw [show readGpr m 11 = (m.regs.get? .x11).map id from rfl,Option.map_id,id_eq] at r
    exact r
  · have r := h.view.regs.gprs 12
    rw [show readGpr m 12 = (m.regs.get? .x12).map id from rfl,Option.map_id,id_eq] at r
    exact r
  · have r := h.view.regs.gprs 1
    rw [show readGpr m 1 = (m.regs.get? .x1).map id from rfl,Option.map_id,id_eq] at r
    exact r
  · have r := h.view.regs.gprs 2
    rw [show readGpr m 2 = (m.regs.get? .x2).map id from rfl,Option.map_id,id_eq] at r
    exact r

theorem HelperImages.head_seen (h : HelperImages layout l initial) (k : Envelope) :
    ∀ q, (RLPHeader.RISCV64.textRegion (headPC l k)).Contains q → layout.observed q := by
  rw [(helper_sites l k).1]
  exact fun q hit => h.seen q (.inl hit)

open Discv5.RLPHeader.RISCV64 (pointer inputValue tag link)

theorem HelperPlatform.header (h : HelperPlatform layout p l state work initial entered)
    (pc : s.pc = linkedAddress l + BitVec.ofNat 64 (listStart kind))
    (top : s.reg 2 + 112 = work)
    (ready : Ready layout p l initial entered (listCall l kind s) m) :
    HeaderWindow layout (storeLayout p) (headPC l kind) state work m := by
  have args := list_args l kind s
  obtain ⟨dst,src,len,back,sp⟩ := ready.registers
  have ret : link m = headBack l kind := by rw [link,back,args.link,pc];rfl
  rw [args.stack,show s.reg 2 = work - 112 by bv_omega] at sp
  obtain ⟨aligned,valid,even,off⟩ := header_site l kind
  refine ⟨h.os.toSpace,ready.view.regs.pc.trans (congrArg some args.pc),aligned,valid,
    h.images.list ready h.os kind,h.os.mapping,h.os.exclusive,?_,?_,?_,⟨_,sp,h.os.aligned⟩,?_,
    ret.symm ▸ even,ret.symm ▸ off,ret.symm ▸ h.listExec kind,?_⟩
  · rw [pointer,dst];rfl
  · rw [inputValue,src];rfl
  · rw [tag,len];rfl
  · rw [link,back];rfl
  · rw [(helper_sites l kind).1];exact h.listRAM _ ready.sys ready.ram

end Discv5.RecordBuild.RISCV64
