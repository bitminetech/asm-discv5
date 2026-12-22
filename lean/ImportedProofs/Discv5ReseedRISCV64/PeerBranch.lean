import ImportedProofs.Discv5ReseedRISCV64.Peer
import ImportedProofs.Discv5ReseedRISCV64.CallSites
import ImportedProofs.Discv5ReseedRISCV64.ObservationGrant

namespace Discv5.Reseed.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 17000
set_option maxHeartbeats 3500000

structure ObservedPeerBranch (layout : TranslatedMemory) (ordinary : Addr → Prop)
    (which : LinkedImage) (child : Child) (base : Addr)
    (m : RegisterMachine) (peer : Option (PeerWrite layout ordinary))
    (out : RegisterMachine) : Prop where
  retirement : PeerLocalPath layout ordinary m [peer] [(callSite which child).instr] out
  effects : NativeEffects (applyPeer m peer) out
  authorized : ∃ cpu, cpu.pc = base + BitVec.ofNat 64 (callSite which child).offset ∧
    VirtualState layout (applyPeer m peer) cpu ∧
    ∀ a ∈ fetchGranules cpu.pc (callSite which child).encoding.width,
      ObservationGranted layout (applyPeer m peer) cpu (callSite which child).encoding.width a

theorem enterChild_peer {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {entered m : RegisterMachine} {initial s : CPU}
    (platform : PeerPlatform layout ordinary entered initial)
    (which : LinkedImage) (child : Child) (base : Addr)
    (atSite : s.pc = base + BitVec.ofNat 64 (callSite which child).offset)
    (loaded : WrapperLoaded which base s.mem) (view : VirtualState layout m s)
    (ready : SystemRegistersAgree entered m) (perms : SamePermission initial s)
    (metadata : RAMFrame ordinary entered m) (executable : WrapperFetchPermission s)
    (even : s.pc.toNat % 2 = 0) (evenDest : (base + childOffset which child).toNat % 2 = 0)
    (peer : Option (PeerWrite layout ordinary)) :
    ∃ out, ObservedPeerBranch layout ordinary which child base m peer out ∧
      VirtualState layout out (callState which child base s) ∧
      SystemRegistersAgree m out ∧ RAMFrame ordinary m out := by
  have system := applyPeer_sys m peer
  have peerFrame := applyPeer_frame m peer
  have projected := applyPeer_view view peer
  obtain ⟨fetch,_⟩ := platform.ram _ s (ready.trans system) perms (metadata.trans peerFrame) projected
  obtain ⟨out,ran,after,kept,_,frame,effects⟩ := enterChild which child base atSite loaded projected
    (platform.native _ (ready.trans system)) fetch executable even evenDest
  have allowed := grantLocalFetches (call_site_linked which child).1 loaded atSite fetch executable even
  exact ⟨out,⟨.cons ran frame (.nil out),effects,⟨s,atSite,projected,allowed⟩⟩,after,system.trans kept,
    peerFrame.trans (frame_widen frame platform.ownsOrdinary)⟩

end Discv5.Reseed.RISCV64
