import ImportedProofs.Discv5OnHandshake.ARM64VerifyRun

namespace Discv5.IDVerify.ARM64
open OnHandshake (Pointers Source VerifyAreas VerifyData staticKey staticRegion verdict
  keyBuffers decodedHeader identity verify_areas VerifyRead)
open OnHandshake.ARM64 (AtChild Resume Back)
open SendMessage (Layout Within)
open OnMessagePacket (challengeSlot callSP childArea local_slice Retained retained_outside)
open PacketEncode.ARM64 (fixedRegs)
open AES128GHASH.RV64 (octets)
open Crypto.Baseline (Region)
open Arm64
set_option maxRecDepth 25000
set_option maxHeartbeats 2200000

variable {k : LinkLayout} {base : OnHandshake.Word} {l : Layout} {q r : Pointers}
  {i i' : OnHandshake.Input} {j : Nat} {src : Source}

theorem verify_pair (a b : Invocation k)
    (call : AtChild base l q .verify a.cpu) (other : AtChild base l r .verify b.cpu)
    (sa : SignatureArgs l j src a.cpu) (sb : SignatureArgs l j src b.cpu)
    (input : inputs a.cpu = identity i j src) (input' : inputs b.cpu = identity i' j src)
    (key : src.key i = src.key i') (challenge : i.challenge j = i'.challenge j)
    (ephemeral : (identity i j src).ephemeralKey = (identity i' j src).ephemeralKey)
    (signature : (identity i j src).signature = (identity i' j src).signature)
    (recipient : i.recipient = i'.recipient)
    (envA : a.Environment) (envB : b.Environment) (tickA tickB : Nat) :
    ∃ outA outB trace, a.Scheduled envA tickA trace outA ∧ b.Scheduled envB tickB trace outB := by
  apply (_root_.ARM64.discv5_id_verify.equal.publicTrace k a b envA envB tickA tickB)
  refine ⟨⟨call.pc.trans other.pc.symm,call.sp.trans other.sp.symm,call.link.trans other.link.symm,
    sa.key.trans sb.key.symm,sa.challenge.trans sb.challenge.symm,sa.header.trans sb.header.symm,
    sa.dest.trans sb.dest.symm,sa.out.trans sb.out.symm⟩,?_,?_,?_,?_,?_⟩
  all_goals rw [input,input']
  · exact key
  · exact challenge
  · exact ephemeral
  · exact recipient
  · exact signature

end Discv5.IDVerify.ARM64
