import ImportedProofs.Secp256k1Sign.RecordLocalCallsRISCV64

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

open Discv5.Copy.RISCV64 (pointer sourcePointer count link LinuxBoundary)

theorem Exclusive.region {a : Addr} {n : Nat} (h : Exclusive layout a n)
    (q : Addr) (inRange : (⟨a,n⟩ : Region).Contains q) :
    ∀ r, layout.observed r → layout.backing r = layout.backing q → r = q := by
  have fit : (⟨a,n⟩ : Crypto.Baseline.Region).Contains q := inRange
  obtain ⟨i,hi,rfl⟩ := contains_offset fit
  exact h i hi

theorem HelperPlatform.copy (h : HelperPlatform layout p l state work initial entered)
    (ready : Ready layout p l initial entered s m) (pc : s.pc = copyPC l)
    (top : s.reg 2 + 112 = work) {back : Addr} (ra : s.reg 1 = back)
    (even : Sail.BitVec.access back 0 = 0#1) (exec : p.executable back)
    (off : ¬(codeRegion (copyPC l)).Contains back)
    {src dst : Region} (ram : LinuxBoundary p m (codeRegion (copyPC l)) src dst)
    (read : ∀ q, src.Contains q → layout.observed q)
    (write : ∀ q, dst.Contains q → layout.observed q)
    (data : ∀ q, dst.Contains q → (initial.mem.perm q).x = false)
    (unique : ∀ q, dst.Contains q → ∀ r, layout.observed r → layout.backing r = layout.backing q → r = q) :
    CopyLoan layout p (copyPC l) src dst m := by
  obtain ⟨ds,sr,len,ret,sp⟩ := ready.registers
  rw [show s.reg 2 = work - 112 by bv_omega] at sp
  have addr : link m = back := by rw [link,ret,ra];rfl
  have region (q : Addr) (hit : (codeRegion (copyPC l)).Contains q) : extraText l q := by
    rw [(helper_sites l .content).2.2.1] at hit
    exact .inr hit
  obtain ⟨valid,aligned,_⟩ := copy_site l
  refine ⟨h.images.code ready h.os,ready.view.regs.pc.trans (congrArg some pc),?_,?_,?_,?_,valid,?_,
    aligned,⟨_,sp,h.os.aligned⟩,addr.symm ▸ even,addr.symm ▸ exec,addr.symm ▸ off,ram,h.os.mapping,
    fun q hit => h.images.seen _ (region q hit),read,write,unique⟩
  · rw [pointer,ds];rfl
  · rw [sourcePointer,sr];rfl
  · rw [count,len];rfl
  · rw [link,ret];rfl
  · intro q hit cell
    have live := h.images.executable q (region q hit)
    rw [data q cell] at live
    exact Bool.false_ne_true live

theorem HelperPlatform.body (h : HelperPlatform layout p l state work initial entered)
    (pc : s.pc = linkedAddress l + BitVec.ofNat 64 (bodyStart kind))
    (top : s.reg 2 + 112 = work)
    (ready : Ready layout p l initial entered (bodyCall l kind s) m) :
    CopyLoan layout p (bodyPC l kind) (scratchInput work) (scratchOutput work) m := by
  have args := body_args l kind s
  have site := (helper_sites l kind).2.1
  obtain ⟨even,off⟩ := (copy_site l).2.2.2.2 kind
  have src : ∀ q, (scratchInput work).Contains q → (⟨work,2112⟩ : Region).Contains q := by
    intro q hit
    simp only [Region.Contains,scratchInput] at *
    omega
  have dst : Slice ⟨work,2112⟩ (scratchOutput work) :=
    window_slice h.os.workValid (by decide) (by decide)
  rw [site]
  exact h.copy ready (args.pc.trans site) (by rw [args.stack,top])
    (by rw [args.link,pc];rfl) even (h.bodyExec kind) off (h.bodyRAM _ ready.sys ready.ram)
    (fun q hit => h.seen q (src q hit)) (fun q hit => h.seen q (dst.contained q hit))
    (fun q hit => h.os.dataOnly q (dst.contained q hit))
    (fun q hit => h.os.exclusive.region q (dst.contained q hit))

theorem HelperPlatform.publish (h : HelperPlatform layout p l state work initial entered)
    {bs : Bytes} (ready : Ready layout p l initial entered t m)
    (top : s.reg 2 + 112 = work) (args : PublishArgs l s t state work bs) :
    CopyLoan layout p (linkedAddress l + relative l .publish) ⟨work,2112⟩ ⟨state,2096⟩ m := by
  obtain ⟨_,_,even,off,_⟩ := copy_site l
  exact h.copy ready args.pc (by rw [args.top,top]) args.back even h.pubExec off
    (h.pubRAM _ ready.sys ready.ram) h.seen h.os.observed h.writes.dataOnly h.unique.region

end Discv5.RecordBuild.RISCV64
