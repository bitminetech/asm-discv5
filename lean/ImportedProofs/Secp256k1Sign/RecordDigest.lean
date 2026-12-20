import ImportedProofs.Secp256k1Sign.RecordBuffer

namespace Discv5.RecordBuild

theorem Buffer.packed {m p bs} (buffer : Buffer m p bs) {bytes : ByteArray}
    (raw : bytes.data.toList = AES128GHASH.RV64.octets m p bs.length) :
    bytes = pack bs := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  rw [raw,buffer.as_octets,pack, List.toList_toArray]

theorem content_digest {x : Input} (fits : (payload x).length ≤ 233)
    {input : Crypto.Reference.ByteList} (packaged : input = Hash.stackInput (pack (content x))) :
    Crypto.Reference.keccak256 input = (0, digest x) := by
  rw [packaged]
  exact (hash_ready x fits).2.2

end Discv5.RecordBuild
