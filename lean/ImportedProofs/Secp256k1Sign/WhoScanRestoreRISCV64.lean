import ImportedProofs.Secp256k1Sign.WhoReturnRISCV64
import ImportedProofs.Secp256k1Sign.WhoAtScanRISCV64

namespace Discv5.OnWhoareyou.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState SamePermission)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.RecordChange.RISCV64 (projection)
open Discv5.RecordBuild.RISCV64 (wrapperObservations)

set_option maxRecDepth 54000
set_option maxHeartbeats 4400000

variable {layout : TranslatedMemory} {ordinary : Addr → Prop} {r : Runtime layout ordinary}
    {p : Placement} {m n z : RegisterMachine} {s t : CPU} {i k : Input}
    {xs : List RequestFind.RISCV64.Access}

open Discv5.PacketEncode.RISCV64 (translation)
open Discv5.RecordChange.RISCV64 (projection)

variable {j : Nat} {side : Party} {u : CPU} {pt qt : Vector UInt8 33}
    {a b : PartySpace} {ev : List Copy.RISCV64.Access}
    {other : TranslatedMemory} {memory} {d : Runtime other memory}
    {m' n' z' : RegisterMachine}

open Discv5.SendMessage (Within)

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Discv5.RecordChange.RISCV64 (Projected)
open Discv5.Reseed.RISCV64 (projectedCPU projectedMemory)
open Discv5.PacketEncode.RISCV64 (ramView)
open EthLibIdentity.Networking.Discv5 (SessionKeys)

attribute [local irreducible] publicKey ephemeral DeriveKeys.reference IDSign.reference
variable {keys keys' : SessionKeys} {sig sig' : ByteArray} {v : CPU} {w w' : RegisterMachine}


open Discv5.RecordChange.RISCV64 (project)
variable {idx : Fin 32} {out out' : PacketEncode.Output} {code : Addr → Prop}
attribute [local irreducible] PacketEncode.reference

open Discv5.RecordChange.RISCV64 (copy_projection)


open Discv5.Reseed.RISCV64 (projected_reg projected_read)
open Discv5.RecordChange.RISCV64 (finish_frame StackSaved WrapperReturnABI exitState)
open Discv5.RequestsResend.RISCV64 (ResultState Execution Settlement Driver Boundary)
open Discv5.LogDistance.RISCV64 (link)
open private reg_eq from ImportedProofs.Secp256k1Sign.WhoPartiesRISCV64

open Discv5.RequestsResend.RISCV64 (ResendStores)
open Discv5.Reseed.RISCV64 (present_of_view)

structure ScanReturn (r : Runtime layout ordinary) (p : Placement) (i : Input)
    (code : Addr → Prop) : Prop where
  ordinaryMap : p.ordinary = ordinary
  stores : ∀ m : RegisterMachine, m.regs.get? .x2 = some (frameSP r.initial) →
    ResendStores p (forResend i).layout m
  text : ∀ q, (r.initial.mem.perm q).x = true → layout.observed q →
    code q ∧ layout.backing q = p.physical q
  access : ExitAccess r
  arch : i.layout.isa = .riscv64
  top : i.layout.childSP = frameSP r.initial
  observed : ∀ q, savedAt r.initial q → layout.observed q
  backing : ∀ q, savedAt r.initial q → layout.backing q = p.physical q
  aligned : r.initial.reg 1 &&& ~~~(1#64) = r.initial.reg 1

theorem ScanReturn.loan (h : ScanReturn r p i code) :
    ∀ q, savedAt r.initial q → scanLoan i.layout code q := by
  rintro q ⟨b,hb,rfl⟩
  have owns : i.layout.own = 112 := by rw [SendMessage.Layout.own,h.arch]
  have size : i.layout.linkBytes = 0 := by rw [SendMessage.Layout.linkBytes,h.arch]; rfl
  exact .inr ⟨b,by omega,by omega,by rw [h.top]⟩

noncomputable def scanEnd (r : Runtime layout ordinary) (s : CPU) (w : RegisterMachine) :=
  projection layout w (invoke r .resend .resend s)

structure Sent (r : Runtime layout ordinary) (p : Placement) (i : Input)
    (code : Addr → Prop) (s : CPU) (w : RegisterMachine) : Prop where
  position : (scanEnd r s w).pc = r.initial.pc + 510
  stack : (scanEnd r s w).reg 2 = frameSP r.initial
  branch : route i = .packet (older i) true
  correct : Correct i code (ramView p w)
  abi : WrapperReturnABI r.initial (exitState (scanEnd r s w))
  native : ∃ final, r.localRun 158 w (scanEnd r s w) .exit final ∧
    Running r final (exitState (scanEnd r s w))
  unchanged : (exitState (scanEnd r s w)).mem = (scanEnd r s w).mem

theorem AtScan.stack (h : AtScan r p i idx keys out s m n z) :
    z.regs.get? .x2 = some (frameSP r.initial) := by
  have live := h.issued.running
  have a2 : z.regs.get? .x2 = some ((invoke r .resend .resend s).reg 2) :=
    reg_eq (live.mapped.regs.gprs 2)
  exact a2.trans (congrArg some h.call.stack)

theorem AtScan.finish (h : AtScan r p i idx keys out s m n z)
    (f : ScanInput i idx keys out code) (ret : ScanReturn r p i code)
    (scan : CompletedScan (forResend i) idx keys out (scanLoan i.layout code) (ramView p z) (ramView p w))
    (result : ResultState (forResend i).layout (forwarded i keys out) idx (scanLoan i.layout code) p z w) :
    Sent r p i (scanLoan i.layout code) s w := by
  have live := h.issued.running
  let u := invoke r .resend .resend s
  have a1 : z.regs.get? .x1 = some (u.reg 1) := reg_eq (live.mapped.regs.gprs 1)
  have pos : (scanEnd r s w).pc = r.initial.pc + 510 := by
    change (w.regs.get? .PC).getD 0 = _
    rw [result.abi.pc,link,a1,Option.getD_some,Option.getD_some]
    exact h.call.back
  have stack : (scanEnd r s w).reg 2 = frameSP r.initial := by
    rw [scanEnd,projection,projected_reg]
    have eq : readGpr w 2 = some (frameSP r.initial) := by
      change (w.regs.get? .x2).map id = _
      rw [result.abi.sp,h.stack]
      rfl
    rw [eq,Option.getD_some]
  have ambient := result.ambient (ret.stores z h.stack)
  have reg : RegistersAgree w (scanEnd r s w) := by
    constructor
    · change w.regs.get? .PC = some ((w.regs.get? .PC).getD 0)
      rw [result.abi.pc]
      rfl
    · intro q
      unfold scanEnd projection
      rw [projected_reg]
      have present := ambient.live (present_of_view live.mapped.regs) q
      cases found : readGpr w q with
      | none => simp [found] at present
      | some => rfl
  have ram := ambient.ram
  rw [ret.ordinaryMap] at ram
  have projectState : Projected layout ordinary z w u :=
    from_registers live.mapped reg ambient.gp ambient.tp ambient.system ram
      ⟨ambient.output,ambient.tags,ambient.choice,ambient.cycles⟩
  have restored : Running r w (scanEnd r s w) := by
    apply live.resume projectState
    intro q exec
    rw [← live.permission] at exec
    by_cases seen : layout.observed q
    · obtain ⟨protectedText,backing⟩ := ret.text q exec seen
      have before := live.mapped.ram q seen
      have after : (scanEnd r s w).mem.read8 q = (w.mem[(layout.backing q).toNat]?).getD 0 :=
        projected_read seen
      rw [backing] at before after
      exact after.trans ((scan.text q (.inl protectedText)).trans before)
    · simp only [projection,projectedCPU,projectedMemory,Arm64.Memory.read8,seen,↓reduceIte]
  have native := restored.finish 158 pos stack ret.access
  have saved : StackSaved r.initial (scanEnd r s w) := by
    constructor
    · intro b hb
      let q := frameSP r.initial + BitVec.ofNat 64 b
      have hit : savedAt r.initial q := ⟨b,hb,rfl⟩
      apply Eq.trans _ (h.saved q hit)
      have before := live.mapped.ram q (ret.observed q hit)
      have after : (scanEnd r s w).mem.read8 q = (w.mem[(layout.backing q).toNat]?).getD 0 :=
        projected_read (ret.observed q hit)
      rw [ret.backing q hit] at before after
      exact after.trans ((scan.text q (ret.loan q hit)).trans before)
    · rw [scanEnd,projection,projected_reg,
        show readGpr w 3 = readGpr z 3 from congrArg (Option.map id) (congrArg Prod.fst result.abi.fixed),
        live.mapped.regs.gprs,Option.getD_some,live.gp]
    · rw [scanEnd,projection,projected_reg,
        show readGpr w 4 = readGpr z 4 from congrArg (Option.map id) (congrArg Prod.snd result.abi.fixed),
        live.mapped.regs.gprs,Option.getD_some,live.tp]
  obtain ⟨abi,mem⟩ := finish_frame saved stack ret.aligned
  obtain ⟨pt,sig,key,derived,sign,enc⟩ := f.packetProof
  exact ⟨pos,stack,(successful f.pending key derived sign enc).1,
    scan.correct f.pending key derived sign enc h.sealed h.post,abi,native,mem⟩

end Discv5.OnWhoareyou.RISCV64
