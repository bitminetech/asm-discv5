import ImportedProofs.Discv5PacketEncode.LinuxSeal.Success
import ImportedProofs.Discv5PacketEncode.LinuxSeal.Permissions

namespace Discv5.PacketSeal.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.AES128GCMAE.RISCV64 (wrapperOutputCapacity callStack outputBuffer callScope)
open Crypto.Reference (gcmRequired)
open Crypto.Baseline (CallAccess Region)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.PacketEncode
open Discv5.PacketEncode.RISCV64 (SealSite sealImage)
open EthLibPacket.Networking.Discv5

set_option maxRecDepth 28000
set_option maxHeartbeats 3800000

variable {base link : Addr} {l : Layout} {i j : Input} {a b : Authdata} {f : Discv5.PacketEncode.Frame}

structure LinuxReturn (held : Addr → Prop) (stack output : Region) (s out : CPU) : Prop where
  returns : out.pc = s.reg 1#5
  stackPointer : out.reg 2#5 = s.reg 2#5
  saved : ∀ j : Fin 13, out.reg (frameSlot j.val).register = s.reg (frameSlot j.val).register
  reserved : ∀ r, r = 3#5 ∨ r = 4#5 → out.reg r = s.reg r
  status : out.reg 10#5 = 0#64
  frame : ∀ p, held p → ¬stack.Contains p → ¬output.Contains p →
    out.mem.read8 p = s.mem.read8 p

def sealBound (i : Input) (a : Authdata) : Nat :=
  max 41 (bodyBudget (clear i a).size i.message.size + 42 + 15)

structure SealTrace (base link : Addr) (l : Layout) (f : Discv5.PacketEncode.Frame)
    (i : Input) (a : Authdata) (events : List (List Access)) : Prop where
  run : ∃ call : Invocation base, SealSite l f link call.cpu ∧ SealArguments call l i a ∧
    gcmRequired call.plaintext ≤ (wrapperOutputCapacity call.cpu).toNat ∧ AcceptedTrace call events

theorem seal_public {u v : Invocation base}
    (left : SealSite l f link u.cpu) (right : SealSite l f link v.cpu)
    (one : SealArguments u l i a) (two : SealArguments v l j b)
    (body : i.message.size = j.message.size)
    (header : (clear i a).size = (clear j b).size) :
    SamePublic u v := by
  have capacity := BitVec.eq_of_toNat_eq (one.capacity.trans two.capacity.symm)
  have lengths : u.plaintext.bytes.size = v.plaintext.bytes.size := by
    rw [one.input,two.input]
    exact body
  have offsets : u.plaintext.offset = v.plaintext.offset := by rw [one.input,two.input]; rfl
  have associated : u.associated.bytes.size = v.associated.bytes.size := by
    rw [one.aad,two.aad]
    exact header
  have payload : u.associated.offset = v.associated.offset := by rw [one.aad,two.aad]; rfl
  refine ⟨?_,capacity,lengths,offsets,associated,payload⟩
  intro r member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact left.link.trans right.link.symm
  · exact left.stack.trans right.stack.symm
  · exact left.arg0.trans right.arg0.symm
  · exact left.arg1.trans right.arg1.symm
  · exact left.arg2.trans right.arg2.symm
  · exact left.arg3.trans right.arg3.symm
  · exact left.arg4.trans right.arg4.symm

theorem SealTrace.public_events {left right : List (List Access)}
    (one : SealTrace base link l f i a left) (two : SealTrace base link l f j b right)
    (body : i.message.size = j.message.size) (header : (clear i a).size = (clear j b).size) :
    left = right := by
  obtain ⟨u,first,args,room,path⟩ := one.run
  obtain ⟨v,second,data,fit,other⟩ := two.run
  exact accepted_public (seal_public first second args data body header) path other room fit

theorem call_seal_linux {s : CPU} {image : Addr → Prop}
    (site : SealSite l f link s) (w : Workspace l f i image)
    (arch : f.isa = .riscv64) (sizes : Buffers l i a) (payloadPresent : i.flag ≠ 1)
    (data : SealData s.mem l f i a)
    (rights : DataRights l f (fun p => s.mem.canRead p 1 = true) (fun p => s.mem.canWrite p 1 = true))
    (loaded : ∀ p, sealImage base p → image p) (host : LinuxImage base s)
    {layout : TranslatedMemory} {ordinary : Addr → Prop} {m : RegisterMachine}
    (seen : ∀ p, layout.observed p → (packetScope l f image).protected p)
    (platform : PeerPlatform layout ordinary m s)
    (view : VirtualState layout m s) (tick : Nat) :
    ∃ events, SealTrace base link l f i a events ∧ events.length ≤ sealBound i a ∧
      (∀ group ∈ events, ∀ a ∈ group, ∀ e ∈ Discv5.Reseed.RISCV64.nativeObservation a,
        CallAccess (packetScope l f image) (memoryEvent e)) ∧
      ∀ peers : List (Option (PeerWrite layout ordinary)), peers.length = events.length →
        ∃ out final asts, PeerLocalPath layout ordinary m peers asts final ∧
          VirtualState layout final out ∧ SystemRegistersAgree m final ∧ RAMFrame ordinary m final ∧
          Discv5.Reseed.RISCV64.NativeEffects m final ∧
          SamePermission s out ∧
          LinuxReturn (packetScope l f image).protected f.gcm f.ciphertext s out ∧
          EncodedByteList out.mem f.ciphertext.base (cipherList i a) := by
  obtain ⟨call,state,_,_,extent,args,delegated⟩ := enter site w arch sizes data rights loaded host
  let loan := callScope base s l.message.bytes 536 1304
  have child : PeerPlatform layout ordinary m call.cpu := by
    rw [state]
    exact child_platform (scope := loan) platform
  have virtual : VirtualState layout m call.cpu := by
    rw [state]
    exact child_virtual_state (scope := loan) view
  have childSite : SealSite l f link call.cpu := by
    rw [state]
    exact ⟨site.stack,site.link,site.arg0,site.arg1,site.arg2,site.arg3,site.arg4⟩
  have room : gcmRequired call.plaintext ≤ (wrapperOutputCapacity call.cpu).toNat := by
    rw [args.input,args.capacity]
    exact sizes.gcmRoom payloadPresent
  obtain ⟨events,trace,bound,access,run⟩ :=
    seal_success_linux call args sizes payloadPresent delegated.read seen child virtual tick
  rw [budget,args.input,args.aad] at bound
  refine ⟨events,⟨call,childSite,args,room,trace⟩,bound,
    fun e he q hq b hb => delegated.access (access e he q hq b hb),?_⟩
  intro peers ticks
  obtain ⟨t,final,asts,path,after,system,ram,effects,_,ret,output⟩ := run peers ticks
  obtain ⟨_,_,_,_,dest,stack⟩ := childSite.regions w.stack arch
  rw [extent,dest] at output ret
  rw [stack,state] at ret
  refine ⟨restoreRights s t,final,asts,path,restored_view after,system,ram,effects,restore_permission s t,
    ⟨ret.returns,ret.stackPointer,ret.saved,ret.reserved,ret.status,?_⟩,?_⟩
  · intro p hp offStack offOutput
    have eq := Crypto.ARM64.Imported.read8_of_cell p (ret.frame p hp offStack offOutput)
    exact eq
  · exact ⟨output.size,output.offset,output.count,output.bytes⟩

end Discv5.PacketSeal.RISCV64
