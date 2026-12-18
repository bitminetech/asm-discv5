import ImportedProofs.Discv5HandleMessage.RISCV64InspectStep

namespace Discv5.HandleMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 1500000

open SendMessage (Layout Word)
open PacketEncode.RISCV64 (ramView view_word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {p : Placement} {base stop : Address} {s : Machine}


variable {initial : Machine}
open SendMessage (Every Within offset_within)
variable {d : SendMessage.Input}

open PacketEncode.RISCV64 (fixedRegs)
open Discv5.Bucket.RISCV64 (pushState)
variable {code : Word → Prop} {t : Machine}

open EthLib.Serialization.Rlp (Item)
open RequestDispatch (Chain)
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort hiding Machine
open Discv5.Reseed.RISCV64
variable {b : Directory} {h : Handler} {id : ByteArray} {xs : List Item} {u : Machine}
open Rlp.Reference (Record itemAt)
variable {c : Driver p base l code d b initial} {outcome : Decision} {fields : List Item} {rs : Array Record}


structure RequestHost (c : Driver p base l code d b initial) (offset : Nat) (tag : UInt8)
    (body : ByteArray) (outcome : Decision) : Prop where
  envelope : EnvelopeHost c offset tag body
  lookup : ∀ s fields, Reaches c (headParts base initial l offset body outcome) s →
    FieldPath l (ramView p s) body tag fields outcome →
    LookupHost p base l code initial s fields
  identifier : ∀ s id xs, Reaches c (headParts base initial l offset body outcome ++ lookupParts base l body outcome) s →
    outcome = .identified id xs (handler tag) →
    IdentifierHost p base l code initial s (firstField l (.bytes id :: xs)) id

def preRoute (base : Address) (initial : Machine) (l : Layout) (offset : Nat)
    (body : ByteArray) (outcome : Decision) :=
  headParts base initial l offset body outcome ++ lookupParts base l body outcome ++ identifierParts base l body outcome

/-- Either validation has already reached the shared epilogue, or the
    bounded ID, its padding, and the complete record table are ready. -/
def ReadyRoute (c : Driver p base l code d b initial) (offset : Nat) (tag : UInt8) (body : ByteArray)
    (outcome : Decision) (s : Machine) :=
  Station p base l code initial s ∧ Tagged l tag s ∧
    ((certified c (headParts base initial l offset body outcome ++ fieldParts base l body outcome) s ∧
      Restorable p base code initial s ∧ outcome.requestId = none) ∨
    (certified c (preRoute base initial l offset body outcome) s ∧
      s.regs.get? .PC = some (sitePC base 75) ∧ ∃ id xs, outcome = .identified id xs (handler tag) ∧
        Stored l (ramView p s) body id xs))

theorem request_prefix (o : Origin p base l code d initial plaintext offset)
    (size : RLPDecode.Site.admits .message body)
    (split : plaintext.data.toList = tag :: body.data.toList)
    (decision : inspect tag body = outcome)
    (env : RequestHost c offset tag body outcome) :
    ∃ z, ReadyRoute c offset tag body outcome z := by
  obtain ⟨s,headPath,frame,held,choice⟩ := decode_prefix o size split env.envelope
  rw [decision] at headPath choice
  rcases choice with ⟨done,reason⟩ | ⟨pc,rs,fields,parsed,table,root,path⟩
  · refine ⟨s,frame,held,.inl ⟨?_,frame.close done,?_⟩⟩
    · rcases reason with rfl | rfl <;> simpa only [fieldParts,List.append_nil] using headPath
    · rcases reason with rfl | rfl <;> rfl
  have lookup := env.lookup s fields headPath.reaches path
  obtain ⟨setup,entry,t,trace,child,bound,abi,_,_,u,check,atField,label,records,result⟩ :=
    frame.field o pc held table root path lookup
  have prep := Block.native (c := c) setup
  have query := queried frame o table root
  have found := Block.field (c := c) fields query entry child bound abi
  rw [← rootFields_eq parsed root] at found
  have validation := Block.native (c := c) check
  have checked : certified c (headParts base initial l offset body outcome ++ lookupParts base l body outcome) u :=
    headPath.extend (prep.append (found.append validation))
  rcases result with ⟨done,reason⟩ | ⟨copy,id,rest,shape,identified,input,small,ptr,len⟩
  · refine ⟨u,atField,label,.inl ⟨?_,atField.close done,?_⟩⟩
    · rcases reason with rfl | rfl | rfl <;> exact checked
    · rcases reason with rfl | rfl | rfl <;> rfl
  subst fields
  have host := env.identifier u id rest checked.reaches identified
  obtain ⟨z,ys,go,transfer,stored,post,cursor,tagged⟩ :=
    atField.identifier o size copy label input small parsed records root rfl ptr len host
  have ranges := id_ranges o.valid input size.2 small
  have save := Block.native (c := c) go
  have issue := identifier_issued (s := u) (q := firstField l (.bytes id :: rest)) (id := id)
    post cursor transfer.2.2.2.1 small
  have move := Block.copy (c := c) issue ranges (by omega) transfer
  rw [← idSource_eq o.valid parsed records root] at move
  refine ⟨z,post,tagged,.inr ⟨?_,cursor,id,rest,identified,stored⟩⟩
  unfold preRoute
  apply checked.extend
  unfold identifierParts
  rw [identified]
  exact save.append move

end Discv5.HandleMessage.RISCV64
