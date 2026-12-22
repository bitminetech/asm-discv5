import ImportedProofs.Discv5PacketEncode.RISCV64PostHost
import ImportedProofs.Discv5PacketEncode.RISCV64SealLoader
import ImportedProofs.Discv5PacketEncode.RISCV64DispatchKeep

namespace Discv5.PacketEncode.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.AES128GCMAE.RISCV64 (wrapperOutputCapacity callStack outputBuffer callScope)
open Crypto.Reference (ByteList)
open Discv5.Bucket.RISCV64 (Placement)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Baseline (CallAccess Region)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.PacketEncode
open Discv5.PacketSeal.RISCV64 (MaskTrace SealTrace call_mask_linux call_seal_linux LinuxReturn LinuxImage MaskImage maskBound sealBound)
open Crypto.Baseline (EnvironmentAccess DataRace)
open EthLibPacket.Networking.Discv5

set_option maxRecDepth 28000
set_option maxHeartbeats 3800000

open Discv5.Bucket.RISCV64 (view)
open Discv5.RISCV64.LinkedFetch

set_option maxRecDepth 35000
set_option maxHeartbeats 3800000

variable {base : BitVec 64} {l : Layout} {i : Input} {a : Authdata}
  {f : Discv5.PacketEncode.Frame} {text : BitVec 64 → Prop}

open LeanRV64D.Functions Discv5.RISCV64.LinuxRAM

theorem seal_invoke {s : RegisterMachine} {linked : LinkedImage} {p : Placement} {cpu : CPU} {stop : BitVec 64}
    (w : Workspace l f i text) (arch : f.isa = .riscv64) (sizes : Buffers l i a)
    (fit : (callerCode base).Valid)
    (mapped : ∀ q, (callerCode base).Contains q → text q)
    (loaded : ImageMapped (view p s) base (image linked))
    (initial : AtBody linked p base stop l f i a text 145 s)
    (tail : TailPointer s l f i a)
    (aligned : Sail.BitVec.access (Transfer.gcm.target linked base) 0 = 0#1)
    (zca : let t := gcmArgs s base l.key l.head l.message.base f.workingSP
      let u := put t .nextPC (fallPC linked base Transfer.gcm.site)
      (currentlyEnabled .Ext_Zca).run u = .ok true u)
    (returnAligned : (sitePC linked base Transfer.gcm.resume).toNat % 2 = 0)
    (prior : SealReady (ramView p s) l f i a)
    (used : i.flag ≠ 1) :
    let t := gcmArgs s base l.key l.head l.message.base f.workingSP
    let child := dispatchTo t (Transfer.gcm.target linked base) (sitePC linked base Transfer.gcm.resume)
    ∀ (_rights : DataRights l f (fun p => cpu.mem.canRead p 1 = true) (fun p => cpu.mem.canWrite p 1 = true))
    (_loadedImage : ∀ p, sealImage (Transfer.gcm.target linked base) p → text p) (_images : SealLoader (Transfer.gcm.target linked base) cpu)
    (_platform : PeerPlatform (translation p (packetScope l f text).protected (packetScope l f text).exclusive) p.ordinary child cpu)
    (_virtual : VirtualState (translation p (packetScope l f text).protected (packetScope l f text).exclusive) child cpu) (_tick : Nat),
    BodyReplay linked base stop s (gcmTrace linked s base l.key l.head l.message.base) t ∧
    BodyReplay linked base stop t [(t, siteAt linked Transfer.gcm.site)] child ∧
    SealSite l f (sitePC linked base Transfer.gcm.resume) cpu ∧
    ∃ events, SealTrace (Transfer.gcm.target linked base) (sitePC linked base Transfer.gcm.resume) l f i a events ∧ (cipherObservations events).length ≤ sealBound i a ∧
      (∀ group ∈ cipherObservations events, ∀ e ∈ group,
        CallAccess (packetScope l f text) (memoryEvent e) ∧
        ∀ peer, EnvironmentAccess (packetScope l f text) peer → ¬DataRace (memoryEvent e) peer) ∧
      ∀ peers : List (Option (PeerWrite (translation p (packetScope l f text).protected (packetScope l f text).exclusive) p.ordinary)), peers.length = events.length →
        ∃ out final asts, PeerLocalPath (translation p (packetScope l f text).protected (packetScope l f text).exclusive) p.ordinary child peers asts final ∧
          VirtualState (translation p (packetScope l f text).protected (packetScope l f text).exclusive) final out ∧ SystemRegistersAgree child final ∧ RAMFrame p.ordinary child final ∧
          Discv5.Reseed.RISCV64.NativeEffects child final ∧
          SamePermission cpu out ∧
          CipherExit p (packetScope l f text).protected f.gcm f.ciphertext (sitePC linked base Transfer.gcm.resume) child final ∧
          EncodedByteList (ramView p final) f.ciphertext.base (cipherList i a) ∧
          final.regs.get? .PC = some (sitePC linked base Transfer.gcm.resume) ∧
          ImageMapped (view p final) base (image linked) ∧ final.regs.get? .x2 = some f.workingSP ∧
          AtBody linked p base stop l f i a text 151 final ∧ TailPointer final l f i a ∧
          Preserved s final ∧ BodyFrame l f text (ramView p s) (ramView p final) ∧
          PacketPrefix (ramView p final) l i a := by
  let t := gcmArgs s base l.key l.head l.message.base f.workingSP
  let child := dispatchTo t (Transfer.gcm.target linked base) (sitePC linked base Transfer.gcm.resume)
  have regs := initial.regs
  have sp := initial.stack
  have pc := initial.pc
  have region := initial.host.preparing
  intro _ _ rights loadedImage images platform virtual tick
  obtain ⟨path,jump,mem,prep,moved⟩ :=
    gcm_jump (l := l) (f := f) arch region pc regs.key regs.head regs.message sp aligned zca
  obtain ⟨atPC,site⟩ := moved cpu virtual.regs
  have ptr : child.regs.get? .x2 = some f.workingSP := by
    have stack : t.regs.get? .x2 = some f.workingSP := (prep.keeps .x2 (by decide)).trans sp
    simp [child,dispatchTo,read_put_other,stack]
  have setup : Preserved s t :=
    ⟨prep.keeps .x9 (by decide),
      prep.keeps .x18 (by decide),
      prep.keeps .x19 (by decide),
      prep.keeps .x20 (by decide),
      prep.keeps .x21 (by decide),
      prep.keeps .x22 (by decide),
      prep.keeps .x23 (by decide),
      prep.keeps .x24 (by decide)⟩
  have pushed : Preserved s child := setup.trans (jump_keep _ _)
  have host := seal_loaded images site atPC returnAligned
  obtain ⟨events,trace,bound,access,run⟩ :=
    seal_at_call w arch sizes fit mapped loaded mem ptr site prior used rights loadedImage host platform virtual tick
  refine ⟨path,jump,site,events,trace,bound,access,?_⟩
  intro peers eq
  obtain ⟨out,final,asts,replay,after,system,ram,effects,same,ret,encoded,cursor,code,stack,kept,body,result⟩ :=
    run peers eq
  have enter : Ambient p s child := (prep.ambient p).dispatch _ _
  have recovered := initial.host.after_cipher (enter.system.trans system) (enter.ram.trans ram) body
  have resume : AtBody linked p base stop l f i a text 151 final :=
    ⟨recovered,cursor,initial.regs.transport (pushed.trans kept),stack⟩
  have ptr' : TailPointer final l f i a := by
    have move : child.regs.get? .x25 = t.regs.get? .x25 := by
      simp [child,dispatchTo,read_put_other]
    exact (cipher_preserved ret).2.trans (move.trans ((prep.keeps .x25 (by decide)).trans tail))
  exact ⟨out,final,asts,replay,after,system,ram,effects,same,ret,encoded,cursor,code,stack,
    resume,ptr',pushed.trans kept,body,result⟩

end Discv5.PacketEncode.RISCV64
