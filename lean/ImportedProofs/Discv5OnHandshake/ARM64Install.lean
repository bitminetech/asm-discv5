import ImportedProofs.Discv5OnHandshake.ARM64PutEntry

namespace Discv5.OnHandshake.ARM64
open SendMessage (Layout tableSlot slot_address)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open SessionFind.ARM64 (table slotData slotAddress context request endpointBytes needle endpoint readSlot)
open Arm64 (State)
open DeriveKeys.ARM64 (copy_octets)
open AES128GHASH.RV64 (octets)

set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {base : Word} {l : Layout} {d : SendMessage.Input} {q : Pointers}
  {i : Input} {k : SessionKeys} {s t : State}

open SessionPut.ExpectedARM64 (EntryPolicy Completed)
open PacketEncode.ARM64 (fixedRegs)

theorem install {text : Word → Prop} (v : l.Valid d) (arch : l.isa = .arm64)
    (call : AtChild base l q .put s) (work : q.work = l.scratch.base)
    (data : Cache l i s.mem) (keys : KeyBytes l i k s.mem)
    (host : PutHost l (childPC base (targetChild .put)) (sitePC base (resumeSite .put)) s text) :
    EntryPolicy (childPC base (targetChild .put)) (sitePC base (resumeSite .put)) s ∧
    ∃ t xs, Completed (childPC base (targetChild .put)) (sitePC base (resumeSite .put)) s t xs ∧ xs.length ≤ 123269 ∧
      Resume base l q .put t ∧ fixedRegs t = fixedRegs s ∧
      t.readReg64 .x0 = (chosenSlot l i).base ∧
      Installed l i k s.mem t.mem := by
  have entry := put_entry v call work data host
  exact ⟨entry,put_run v arch call work data keys entry⟩

end Discv5.OnHandshake.ARM64
