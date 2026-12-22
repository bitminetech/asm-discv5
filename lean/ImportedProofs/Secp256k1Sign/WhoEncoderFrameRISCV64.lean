import ImportedProofs.Secp256k1Sign.WhoAtEncoderRISCV64
import ImportedProofs.Secp256k1Sign.WhoEncoderStack
import ImportedProofs.Secp256k1Sign.WhoEncodeRISCV64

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


open Discv5.Reseed.RISCV64 (present_of_view projected_reg)
open Discv5.PacketEncode.RISCV64 (Ambient Entry Execution Outcome LinkedImage Restored)

theorem encoder_projection {base back : Addr} {linked : LinkedImage} {code : Addr → Prop}
    {peer tick tr} (view : VirtualState layout m s)
    (entry : Entry linked p base (encoder i j) i.layout.frame (packet i j pt keys sig)
      (SendMessage.encoderLoan i.layout code) m)
    (run : Execution linked p base (encoder i j) i.layout.frame (packet i j pt keys sig)
      (SendMessage.encoderLoan i.layout code) peer tick m tr n)
    (input : i.Valid) (wait : waiting i = some j) (pc : n.regs.get? .PC = some back)
    (result : Outcome p (encoder i j) i.layout.frame (packet i j pt keys sig)
      (SendMessage.encoderLoan i.layout code) m n) :
    Projected layout p.ordinary m n s := by
  obtain ⟨status,_,value⟩ := result
  have ready := value.checked.symm.trans (encoded input wait value).1
  obtain ⟨_,out,otherRun,ambient,_⟩ := entry.run_success _root_.RISCV64.discv5_copy.equal
    _root_.RISCV64.discv5_store_be.equal peer tick ready
  have same : n = out := run.unique otherRun
  subst out
  have regs : RegistersAgree n (projection layout n s) := by
    constructor
    · change n.regs.get? .PC = some ((n.regs.get? .PC).getD 0)
      rw [pc]
      rfl
    · intro q
      unfold projection
      rw [projected_reg]
      have present := ambient.live (present_of_view view.regs) q
      cases found : readGpr n q with
      | none => simp [found] at present
      | some => rfl
  exact from_registers view regs ambient.gp ambient.tp ambient.system ambient.ram
    ⟨ambient.output,ambient.tags,ambient.choice,ambient.cycles⟩

end Discv5.OnWhoareyou.RISCV64
