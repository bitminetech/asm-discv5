import ImportedProofs.Secp256k1Sign.RecordUpdate
import ImportedProofs.Secp256k1Sign.RecordReturnRISCV64

namespace Discv5.RecordBuild.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Baseline (Region)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState NativeEffects PeerWrite projectedCPU applyHistory)
open Discv5.Copy.RISCV64 (Placement)
open Discv5.RLPUInt.RISCV64 (pointer inputValue link output result textRegion Entry CodeLoaded LinuxBoundary)
open Discv5.RLPUInt.RISCV64.Scheduled (Authority Interleaved)

set_option maxRecDepth 35000
set_option maxHeartbeats 2600000

variable {layout : TranslatedMemory} {p : Placement} {l : LinkLayout} {state work : Addr}
  {initial s t : CPU} {entered m u : RegisterMachine} {x : Input} {sk : Vector UInt8 32}

structure SeedGrant (layout : TranslatedMemory) (p : Placement) (l : LinkLayout) (state work : Addr)
    (m : RegisterMachine) : Prop extends Space state work where
  code : CodeLoaded (storeLayout p) (sequenceBase l) m
  ret : p.executable (sequenceResume l)
  platform : LinuxBoundary (storeLayout p) m (textRegion (sequenceBase l)) ⟨work,2112⟩
  observed : ∀ q, (textRegion (sequenceBase l)).Contains q → layout.observed q

theorem SeedGrant.entry (g : SeedGrant layout p l state work m)
    (os : LoopPlatform layout p l state work initial entered) (seen : ObservedWork layout work)
    (atCall : AtSequence l initial m) (dst : frameSP initial + 112 = work)
    (space : (frameSP initial).toNat + 2224 ≤ 2^64) :
    Entry (storeLayout p) m (sequenceBase l) ∧
      Authority layout p.ordinary (storeLayout p) (sequenceBase l) m := by
  have ptr : pointer m = work := by simp only [pointer,atCall.dst,Option.getD_some,dst]
  have limit : (output m).size ≤ 9 := RLPUInt.reference_bound _
  have narrow : ∀ q, (output m).Contains q → (⟨work,2112⟩ : Region).Contains q := by
    intro q hit
    have addr : (output m).base = work := ptr
    simp only [Region.Contains,addr] at hit ⊢
    omega
  have sp : frameSP initial = work - 112 := by bv_omega
  constructor
  · apply atCall.entry (sp.symm ▸ os.aligned) space g.code g.ret
    let a := g.platform
    exact ⟨a.user,a.profile,a.fetchRAM,fun s keep frame q hit => a.storeRAM s keep frame q (narrow _ hit),
      a.execGrant,fun q hit => a.writeGrant q (narrow _ hit),a.codeOrdinary,
      fun q hit => a.outputOrdinary q (narrow _ hit),
      fun q b hit inside => a.disjoint q b hit (narrow _ inside),
      fun q b hit inside => a.distinct q b (narrow _ hit) (narrow _ inside)⟩
  · refine ⟨fun _ h => h,?_,?_⟩
    · intro w i fit
      have bound : RLPUInt.Image.riscv64Bytes.length ≤ 76 := by decide +kernel
      change p.physical _ ≠ _
      rw [os.mapping]
      exact w.apart _ (g.observed _ (offset_in (sequence_geometry l).1 (by omega)))
    · intro w q hit
      change p.physical _ ≠ _
      rw [os.mapping]
      exact w.apart _ (seen _ (narrow _ hit))

theorem seed_fields (g : SeedGrant layout p l state work m)
    (os : LoopPlatform layout p l state work initial entered) (seen : ObservedWork layout work)
    (atCall : AtSequence l initial m) (dst : frameSP initial + 112 = work)
    (space : (frameSP initial).toNat + 2224 ≤ 2^64)
    (ready : Ready layout p l initial entered s m) (tableOK : StateInput s.mem state x sk)
    (ptr : s.reg 9 = state) (sp : s.reg 2 = work - 112)
    (seq : initial.mem.read64 (initial.reg 10 + 104) = x.seq.toBitVec)
    (plan : Policy layout p) (tick : Nat) :
    ∃ last trace t q r, EncodedSequence (storeLayout p) l x m last trace ∧
      VirtualState layout last t ∧ t.mem = s.mem.writeBytes work (prefixBytes x 0) ∧
      Interleaved layout p.ordinary (storeLayout p) (sequenceBase l) m (during plan tick trace.length) trace q ∧
      NativeEffects m r ∧ Segment layout p l plan (tick+trace.length) t (slice l 18 1) q r ∧
      StateKept s.mem (execute begins t).mem state ∧
      LocalWrite work false s.mem (execute begins t).mem ∧
      Head layout p l initial entered state work x sk 0 (linkedAddress l + 0x2a)
        (prefixBytes x 0) (execute begins t) r := by
  obtain ⟨entry,auth⟩ := g.entry os seen atCall dst space
  obtain ⟨last,trace,run⟩ := atCall.encode entry seq
  have lim : (prefixBytes x 0).length ≤ 9 := by rw [prefix_zero];exact RLPUInt.reference_bound _
  have dst' : pointer m = work := by simp only [pointer,atCall.dst,Option.getD_some,dst]
  have exc : Exclusive layout work (prefixBytes x 0).length :=
    fun i hi => os.exclusive i (by omega)
  obtain ⟨ram,buf⟩ := run.project ready.view.ram os.mapping dst' exc
  obtain ⟨path,view,pc,sys,eff,frame,stack,reg,_,cur⟩ :=
    run.resume entry ready.view ram auth _ (during_length plan tick _)
  have resumed := ready.write os view sys frame (off := 0) (bs := prefixBytes x 0)
    (by omega) (by simp only [BitVec.add_zero];rfl)
  let hist := (during plan tick trace.length).reverse
  have next := resumed.history os hist
  have ip : link m = linkedAddress l + 0x28 := by rw [link,atCall.ret];rfl
  obtain ⟨steps,kept,back,index⟩ := index_effect next.caller (pc.trans ip)
  obtain ⟨r,ran,finish,effects⟩ := next.linear os steps kept.memory _ (window_length plan (tick+trace.length) _)
  have preserve := g.toSpace.kept s.mem 0 (prefixBytes x 0) (by omega)
  rw [BitVec.add_zero] at preserve
  refine ⟨last,trace,_,_,r,run,view,rfl,path,eff.trans ((history_effects (p := p) hist last).trans effects),ran,?_,?_,
    finish,back,kept.stack.trans (stack.trans sp),?_,kept.cursor.trans (cur.trans ?_),
    kept.stateReg.trans (reg.trans ptr),index,?_⟩
  · rw [kept.memory]
    exact preserve
  · rw [kept.memory]
    simpa only [BitVec.add_zero] using local_write s.mem work false 0 (prefixBytes x 0) (by omega)
  · rw [kept.memory];exact tableOK.keep preserve
  · rw [dst']
  · rw [kept.memory];exact buf

end Discv5.RecordBuild.RISCV64
