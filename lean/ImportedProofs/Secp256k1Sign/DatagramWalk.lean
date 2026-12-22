import ImportedProofs.Secp256k1Sign.DatagramDecisionTrace

namespace Discv5.OnDatagram

def beforeCall (family code tag : Word) (last : Block) : List Block :=
  [.entry,.call .copyEndpoint,.family] ++ (if family = 4#64 then [.clear] else []) ++
    [.packet,.call .copyPacket,.decode,.call .packetDecode,.status] ++
    (if code = 0 then [.message] else []) ++
    (if code = 0 then if tag = 0 then [] else [.challenge] else []) ++ [last]

def afterCall : Option Handler → List Block
  | none => []
  | some .message => [.afterMessage,.exit]
  | some .whoareyou => [.afterChallenge,.exit]
  | some .handshake => [.exit]

theorem branch_path {i : Input} {family code tag : Word}
    (read : family = i.sender.family) (test : code = status i)
    (selects : ∀ d, reference i = some d → fromFlag tag = d.destination) :
    beforeCall family code tag (nextBlock i) ++ afterCall (route i).destination = path (route i) := by
  unfold beforeCall nextBlock path route
  rw [read,test,status]
  cases sel : reference i with
  | none =>
    by_cases ip : i.sender.family = 4#64 <;>
      simp (config := {decide := true}) [ip,afterCall,select]
  | some d =>
    have eq := selects d sel
    simp only [Option.map_some,← eq,Option.isSome_some,↓reduceIte]
    by_cases ip : i.sender.family = 4#64 <;>
      by_cases first : tag = 0#64 <;> by_cases second : tag = 1#64 <;>
      simp [ip,first,second,afterCall,select,fromFlag,Handler.edge]

end Discv5.OnDatagram
