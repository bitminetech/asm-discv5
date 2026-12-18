import ImportedProofs.Discv5OnMessagePacket.RISCV64OpenDet

namespace Discv5.MessageDecrypt.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Reference (AES128Key ByteList)
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Reseed.RISCV64 (TranslatedMemory PeerLocalPath PeerWrite ScheduledCopyPath)

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

variable {layout : TranslatedMemory} {ordinary : Addr → Prop} {linked : LinkedImage} {base : Addr}
  {s : CPU} {m n t : RegisterMachine} {peers : List (Option (PeerWrite layout ordinary))}
  {packet : ByteList} {header : Header} {key : AES128Key} {capacity : Nat}
  {plan : PeerPlan layout ordinary} {tick : Nat} {a b : List Access}

theorem LongRun.final_eq
    (la : LongRun layout ordinary linked s packet header key capacity plan tick m n a)
    (rb : LongRun layout ordinary linked s packet header key capacity plan tick m t b) : n = t := by
  have same : PublicInput s s packet packet header header key key capacity :=
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,Iff.rfl⟩
  obtain ⟨_,_,_,_,_,_,c₁,o₁,_,call₁,events₁, prep₁,jump₁,copy₁,_,enter₁,jal₁, regs₁,cap₁,_,_,_,_,_,sealed₁,aad₁,ref₁,shape₁,_,_,gcm₁,status₁,
    _,_,u₁,step₁,restore₁,return₁,stack₁,trace₁⟩ := la
  obtain ⟨_,_,_,_,_,_,c₂,o₂,_,call₂,events₂, prep₂,jump₂,copy₂,_,enter₂,jal₂, regs₂,cap₂,_,_,_,_,_,sealed₂,aad₂,ref₂,shape₂,_,_,gcm₂,status₂,
    _,_,u₂,step₂,restore₂,return₂,stack₂,trace₂⟩ := rb
  have regPublic (r : Reg) (hit : r ∈ ([1#5,2#5,10#5,11#5,12#5,13#5,14#5] : List Reg)) :
      call₁.cpu.reg r = call₂.cpu.reg r := by
    rw [regs₁.2, regs₂.2]
    exact public_open_registers same regs₁.1 regs₂.1 r hit
  have publicCall : Open.SamePublic call₁ call₂ := by
    refine ⟨regPublic, BitVec.eq_of_toNat_eq (cap₁.trans cap₂.symm), ?_, ?_, ?_, ?_, ?_⟩
    all_goals first | rw [sealed₁,sealed₂] | rw [aad₁,aad₂] | rw [ref₁,ref₂]
  have child := Open.invocation_trace_public publicCall shape₁ shape₂
  have code : o₁.reg 10#5 = o₂.reg 10#5 := by
    rw [status₁, status₂, ref₁, ref₂]
  have status : statusSites linked o₁ = statusSites linked o₂ := by simp only [statusSites, code]
  cases prep₁.final_eq prep₂
  cases scalar_final_eq jump₁ jump₂
  cases copy_final_eq copy₁ copy₂
  cases enter₁.final_eq enter₂
  cases scalar_final_eq jal₁ jal₂
  rw [child] at gcm₁ step₁ restore₁ return₁
  cases scalar_final_eq gcm₁ gcm₂
  rw [status] at step₁ restore₁ return₁
  cases scalar_final_eq step₁ step₂
  cases restore₁.final_eq restore₂
  exact return₁.final_eq return₂

theorem WholeRun.unique
    (entry : ParentEntry linked s packet header key capacity)
    (left : WholeRun layout ordinary linked s packet header key capacity m plan tick a n)
    (right : WholeRun layout ordinary linked s packet header key capacity m plan tick b t) :
    n = t ∧ a = b := by
  refine ⟨?_,whole_observations_public ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,Iff.rfl⟩
    entry entry left right⟩
  obtain ⟨_,_,first,_,last⟩ := left
  obtain ⟨_,_,first',_,last'⟩ := right
  cases first.final_eq first'
  by_cases short : (sealed packet.bytes header).size < 17
  · rw [if_pos short] at last last'
    exact last.final_eq last'
  · rw [if_neg short] at last last'
    exact last.final_eq last'

end Discv5.MessageDecrypt.RISCV64
